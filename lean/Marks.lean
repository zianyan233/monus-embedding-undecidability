import Layers

/-! Realize the entire finite marked diagram with the three levels
0, 1, 2 and the designated group shifts. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u v w
variable {G : Type u} [Group G]
variable {s : Finset G} {i j : Level} {g : G}

def Z (i j : Level) (hb : g⁻¹ ∈ s) := put s j i (revhole g) (reverse_gap i j hb)
def M (i j : Level) (hb : g⁻¹ ∈ s) (r : Flavor) :=
  put s j i (revmask g r) (reverse_mask i j hb r)

variable (h : i < j) (hg : g ∈ s) (hb : g⁻¹ ∈ s)

theorem plug_i : go h hg * Z i j hb + E s i = J s i i := by
  apply embed_inj s
  simp only [map_add,map_mul,go,Z,E,J,embed_put,Matrix.single_mul_single_same,
    ←Matrix.single_add,plug_left]

theorem plug_j : Z i j hb * go h hg + E s j = J s j j := by
  apply embed_inj s
  simp only [map_add,map_mul,go,Z,E,J,embed_put,Matrix.single_mul_single_same,
    ←Matrix.single_add,plug_right]

theorem upper (i j : Level) (r : Flavor) : J s j i ≤ Z i j hb + M i j hb r := by
  refine ⟨mist s j i r,?_⟩
  apply embed_inj s
  simp only [map_add,Z,M,J,mist,embed_put,←Matrix.single_add,plug_noisy]

def marked : Arrow (T s) (layer s i) (layer s j) (go h hg) where
  J := J s j i
  Z := Z i j hb
  M := M i j hb
  N := mist s i i
  P := mist s j j
  l := by
    apply embed_inj s
    simp only [map_mul,layer,go,E,embed_put,Matrix.single_mul_single_same,one_mul]
  r := by
    apply embed_inj s
    simp only [map_mul,layer,go,E,embed_put,Matrix.single_mul_single_same,mul_one]
  allL := go_all h hg
  allR := all_go h hg
  typeJ := by
    apply embed_inj s
    simp only [map_mul,layer,E,J,embed_put,Matrix.single_mul_single_same,one_mul,mul_one]
  typeZ := by
    apply embed_inj s
    simp only [map_mul,layer,E,Z,embed_put,Matrix.single_mul_single_same,one_mul,mul_one]
  gapL := by
    rw [show (layer s i).E = E s i from rfl,plug_i h hg hb]
    apply embed_inj s
    simp only [map_mul,go,J,embed_put,Matrix.single_mul_single_same,(act_coarse e_u g).1]
  gapR := by
    rw [show (layer s j).E = E s j from rfl,plug_j h hg hb]
    apply embed_inj s
    simp only [map_mul,go,J,embed_put,Matrix.single_mul_single_same,(act_coarse e_u g).2]
  slackL := (le_self_add.trans_eq (plug_i h hg hb)).trans (J_tiny s i i)
  slackR := (le_self_add.trans_eq (plug_j h hg hb)).trans (J_tiny s j j)
  upper := upper hb i j
  noiseL r := by
    apply embed_inj s
    simp only [map_add,map_mul,layer,go,E,M,mist,embed_put,Matrix.single_mul_single_same,
      mask_left,Matrix.single_add]
  noiseR r := by
    apply embed_inj s
    simp only [map_add,map_mul,layer,go,E,M,mist,embed_put,Matrix.single_mul_single_same,
      mask_right,Matrix.single_add]
  missL := missing s i
  missR := missing s j

variable {A : Type v} {B : Type w} [Fintype A]
variable (P : Square A B) (f : A → G)
  (inj : Function.Injective f)
  (op : ∀ x y, f (P.op x y) = f (P.inc x)*f (P.inc y))

lemma front (a : A) : f a ∈ palette f :=
  Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem f (Finset.mem_univ a)))

lemma back (a : A) : (f a)⁻¹ ∈ palette f :=
  Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image_of_mem (fun b => (f b)⁻¹) (Finset.mem_univ a)))

def label : Mark P (Table (palette f)) where
  T := T (palette f)
  i := layer (palette f) 0
  j := layer (palette f) 1
  k := layer (palette f) 2
  L x := go (show (0:Level) < 1 by decide) (front f (P.inc x))
  R x := go (show (1:Level) < 2 by decide) (front f (P.inc x))
  D x := go (show (0:Level) < 2 by decide) (front f x)
  left x := marked (by decide) (front f (P.inc x)) (back f _)
  right x := marked (by decide) (front f (P.inc x)) (back f _)
  direct x := marked (by decide) (front f x) (back f _)
  product x y := by
    apply embed_inj (palette f)
    simp only [map_mul,go,embed_put,Matrix.single_mul_single_same,perm_mul,op]
  distinguish := by
    intro x y he
    apply inj
    apply mark_unique
    have a := congrArg (fun t => embed (palette f) t 0 2) he
    simpa only [map_add,go,embed_put,Matrix.add_apply,Matrix.single_apply_same,embed_T] using a

end
#print axioms plug_i
#print axioms plug_j
#print axioms upper
#print axioms marked
#print axioms label
end MonusDecision.Block
