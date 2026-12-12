import Defects
import Mathlib.Algebra.Ring.Subsemiring.Basic
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-! Admissible group labels for a word with n exceptional factors
travelling i → j have length at most j − i + 3n. The allowance is
additive under concatenation; once n reaches three, the block is coarse. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u
variable {G : Type u} [Group G]

def ball (s : Finset G) : ℕ → Finset G
  | 0 => {1}
  | n+1 => s.biUnion (fun g => (ball s n).image (g*·))

lemma ball_one {s : Finset G} {g : G} (h : g ∈ s) : g ∈ ball s 1 := by
  simp only [ball]
  exact Finset.mem_biUnion.mpr ⟨g,h,Finset.mem_image.mpr ⟨1,by simp,mul_one g⟩⟩

lemma ball_times {s : Finset G} {g h : G} {m n : ℕ}
    (a : g ∈ ball s m) (b : h ∈ ball s n) : g*h ∈ ball s (m+n) := by
  induction m generalizing g with
  | zero =>
    simp only [ball,Finset.mem_singleton] at a
    simpa only [a,one_mul,zero_add]
  | succ m ih =>
    rw [ball] at a
    obtain ⟨u,hu,v⟩ := Finset.mem_biUnion.mp a
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp v
    rw [Nat.succ_add,ball,mul_assoc]
    exact Finset.mem_biUnion.mpr ⟨u,hu,Finset.mem_image.mpr ⟨w*h,ih hw,rfl⟩⟩

lemma ball_size (s : Finset G) (n : ℕ) : (ball s n).card ≤ s.card^n := by
  induction n with
  | zero => simp [ball]
  | succ n ih =>
    rw [ball,pow_succ']
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _g ∈ s, s.card^n :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le.trans ih
      _ = s.card*s.card^n := by rw [Finset.sum_const,smul_eq_mul]

def Basic (s : Finset G) (i j : Level) (x : K G) : Prop :=
  Coarse x ∨ ∃ (g : G) (w : List Event) (m : ℕ),
    w.length ≤ 2 ∧ g ∈ ball s m ∧ m+i.val ≤ j.val+3*w.length ∧ x=token g w

lemma basic_times {s : Finset G} {i j k : Level} {x y : K G}
    (a : Basic s i j x) (b : Basic s j k y) : Basic s i k (x*y) := by
  rcases a with u|⟨g,v,m,hv,hg,hm,rfl⟩ <;> rcases b with t|⟨h,w,n,hw,hh,hn,rfl⟩
  · exact Or.inl (coarse_times u t)
  · exact Or.inl (coarse_token u h w).2
  · exact Or.inl (coarse_token t g v).1
  rw [token_mul]
  by_cases e : (v++w).length ≤ 2
  · exact Or.inr ⟨g*h,v++w,m+n,e,ball_times hg hh,by rw [List.length_append]; omega,rfl⟩
  · exact Or.inl (token_long _ _ (Nat.lt_of_not_ge e))

def Span (s : Finset G) (i j : Level) := AddSubmonoid.closure {x | Basic s i j x}

lemma inside {s : Finset G} {i j : Level} {x : K G}
    (a : Basic s i j x) : x ∈ Span s i j := AddSubmonoid.subset_closure a

lemma plain (s : Finset G) (i j : Level) {x : K G} (h : Coarse x) :
    x ∈ Span s i j := inside (.inl h)

lemma span_times {s : Finset G} {i j k : Level} {x y : K G}
    (a : x ∈ Span s i j) (b : y ∈ Span s j k) : x*y ∈ Span s i k := by
  unfold Span at a b
  induction a using AddSubmonoid.closure_induction with
  | mem u hu =>
    induction b using AddSubmonoid.closure_induction with
    | mem v hv => exact inside (basic_times (j:=j) hu hv)
    | zero => rw [mul_zero]; exact (Span s i k).zero_mem
    | add _ _ _ _ f g => rw [mul_add]; exact (Span s i k).add_mem f g
  | zero => rw [zero_mul]; exact (Span s i k).zero_mem
  | add _ _ _ _ f g => rw [add_mul]; exact (Span s i k).add_mem f g

lemma identity (s : Finset G) (i : Level) : (1 : K G) ∈ Span s i i := by
  apply inside
  exact Or.inr ⟨1,[],0,by simp,by simp [ball],by simp,by simp [token]⟩

lemma forward (s : Finset G) {i j : Level} (h : i<j) {g : G} (hg : g ∈ s) :
    perm g ∈ Span s i j := by
  apply inside
  change i.val < j.val at h
  exact Or.inr ⟨g,[],1,by simp,ball_one hg,by simp;omega,by simp [token]⟩

lemma gap (s : Finset G) (i : Level) : (hole : K G) ∈ Span s i i := by
  apply inside
  exact Or.inr ⟨1,[none],0,by simp,by simp [ball],by simp,by simp [token,special]⟩

def revhole (g : G) : K G := perm g⁻¹*hole+off
def revmask (g : G) (r : Flavor) : K G := token g⁻¹ [some r]

lemma reverse_gap {s : Finset G} (i j : Level) {g : G} (hg : g⁻¹ ∈ s) :
    revhole g ∈ Span s j i := by
  apply (Span s j i).add_mem _ (plain s j i e_off)
  apply inside
  exact Or.inr ⟨g⁻¹,[none],1,by simp,ball_one hg,by simp;omega,by simp [token,special]⟩

lemma reverse_mask {s : Finset G} (i j : Level) {g : G} (hg : g⁻¹ ∈ s) (r : Flavor) :
    revmask g r ∈ Span s j i := by
  apply inside
  exact Or.inr ⟨g⁻¹,[some r],1,by simp,ball_one hg,by simp;omega,rfl⟩

end
#print axioms ball_size
#print axioms basic_times
#print axioms span_times
#print axioms reverse_gap
#print axioms reverse_mask
end MonusDecision.Block
