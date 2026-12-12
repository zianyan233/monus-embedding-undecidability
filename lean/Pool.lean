import Graded

/-! Uniform count independent of the representing group. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u v
variable {G : Type u} [Group G]

/-- All exception lists of length at most two. -/
def short : Finset (List Event) :=
  insert [] ((Finset.univ.image (fun a : Event => [a])) ∪
    (Finset.univ.image (fun p : Event × Event => [p.1,p.2])))

lemma short_mem {w : List Event} (h : w.length ≤ 2) : w ∈ short := by
  match w with
  | [] => exact Finset.mem_insert_self _ _
  | [a] => exact Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩))
  | [a,b] => exact Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a,b),Finset.mem_univ _,rfl⟩))
  | _::_::_::_ => simp at h

lemma short_size : short.card ≤ 13 := by
  unfold short
  apply (Finset.card_insert_le _ _).trans
  have k (s t : Finset (List Event)) (h : s.card ≤ 3) (l : t.card ≤ 9) :
      (s ∪ t).card + 1 ≤ 13 :=
    Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add h l)) _
  apply k <;> apply Finset.card_image_le.trans <;>
    simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Event,Flavor]
  all_goals decide

def values {A : Type v} [Fintype A] {B : Type u} (f : A → B) : Finset B :=
  Finset.univ.image f

lemma values_mem {A : Type v} [Fintype A] {B : Type u} (f : A → B) (x : A) : f x ∈ values f :=
  Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩

lemma values_size {A : Type v} [Fintype A] {B : Type u} (f : A → B) : (values f).card ≤ Fintype.card A :=
  Finset.card_image_le.trans Finset.card_univ.le

attribute [irreducible] values

def pool (s : Finset G) : Finset (K G) :=
  (values (paint (G:=G))) ∪
    (((ball s 8) ×ˢ short).image fun p => token p.1 p.2)

def words (n : ℕ) := (3^13)^13 + n^8 * 13

lemma pool_size (s : Finset G) : (pool s).card ≤ words s.card := by
  unfold pool words
  apply (Finset.card_union_le _ _).trans
  apply Nat.add_le_add
  · apply (values_size _).trans
    change Fintype.card (Fin 13 → Fin 13 → Digit) ≤ _
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,
      show Fintype.card Digit=3 by decide]
  · apply Finset.card_image_le.trans
    rw [Finset.card_product]
    exact Nat.mul_le_mul (ball_size _ _) short_size

lemma ball_enlarge {s : Finset G} (e : 1 ∈ s) {m n : ℕ} (h : m ≤ n) {g : G}
    (p : g ∈ ball s m) : g ∈ ball s n := by
  induction h with
  | refl => exact p
  | step _ ih =>
    rw [ball]
    exact Finset.mem_biUnion.mpr ⟨1,e,Finset.mem_image.mpr ⟨_,ih,one_mul _⟩⟩

lemma pool_mem {s : Finset G} (e : 1 ∈ s) {i j : Level} {x : K G}
    (p : Basic s i j x) : x ∈ pool s := by
  rw [pool, Finset.mem_union]
  rcases p with ⟨u,hu⟩|⟨g,w,m,h,hg,k,hx⟩
  · rw [hu]; exact Or.inl (values_mem _ u)
  · have h8 : m ≤ 8 := by omega
    exact Or.inr (Finset.mem_image.mpr
      ⟨(g,w),Finset.mem_product.mpr ⟨ball_enlarge e h8 hg,short_mem h⟩,hx.symm⟩)

omit [Group G] in
lemma clip_smul (n : ℕ) (a : K G) : (Digit.cap n).val • a = n • a := by
  have fixed (m : ℕ) : (m+2) • a = a+a := by
    induction m with
    | zero => rw [zero_add,two_nsmul]
    | succ m ih => rw [Nat.succ_add,succ_nsmul,ih,Kernel.twice]
  match n with
  | 0 | 1 => rfl
  | m+2 =>
    change 2 • a = _
    rw [two_nsmul,fixed]

def combos (s : Finset G) : Finset (K G) :=
  values (fun f : (pool s) → Digit => ∑ z : (pool s), (f z).val • z.val)

lemma combos_mem {s : Finset G} (e : 1 ∈ s) {i j : Level} {x : K G}
    (p : x ∈ Span s i j) : x ∈ combos s := by
  have a : {x | Basic s i j x} ⊆ (↑(pool s) : Set (K G)) :=
    by intro z hz; change z ∈ pool s; exact pool_mem (i:=i) (j:=j) e hz
  obtain ⟨f,_,hf⟩ := AddSubmonoid.mem_closure_finset.mp (AddSubmonoid.closure_mono a p)
  unfold combos
  refine (Eq.mp (congrArg (fun y => y ∈ _) ?_) (values_mem _ (fun z => Digit.cap (f z.val))))
  change (∑ z : (pool s), (Digit.cap (f z.val)).val • z.val) = x
  simp only [clip_smul]
  rw [Finset.univ_eq_attach]
  exact ((pool s).sum_attach fun z => f z • z).trans hf

lemma combos_size (s : Finset G) : (combos s).card ≤ 3^words s.card := by
  unfold combos
  apply (values_size _).trans
  rw [Fintype.card_fun,Fintype.card_coe,show Fintype.card Digit=3 by decide]
  exact Nat.pow_le_pow_right (by decide) (pool_size s)

/-- A symmetric finite palette of labels for the group shifts. -/
def palette {A : Type v} [Fintype A] (f : A → G) :=
  insert (1:G) (Finset.univ.image f ∪ Finset.univ.image (fun a => (f a)⁻¹))

lemma palette_size {A : Type v} [Fintype A] (f : A → G) :
    (palette f).card ≤ Fintype.card A + Fintype.card A + 1 := by
  unfold palette
  apply (Finset.card_insert_le _ _).trans
  apply Nat.add_le_add_right
  apply (Finset.card_union_le _ _).trans
  exact Nat.add_le_add (Finset.card_image_le.trans (Finset.card_univ.le))
    (Finset.card_image_le.trans (Finset.card_univ.le))

end
#print axioms pool_size
#print axioms pool_mem
#print axioms combos_size
#print axioms combos_mem
#print axioms palette_size
end MonusDecision.Block
