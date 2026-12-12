import FiniteSource
import KernelOps

/-! Diagonal layer units, covers and the translating matrix. In particular,
the inequalities have witnesses in the finite source, not just its ambient. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u
variable {G : Type u} [Group G]

def put (s : Finset G) (i j : Level) (b : K G) (hb : b ∈ Span s i j) : Table s :=
  ⟨Matrix.single i j b,by
    intro c d
    rw [Matrix.single_apply]
    split
    · next e => obtain ⟨rfl,rfl⟩ := e; exact hb
    · exact (Span s c d).zero_mem⟩

@[simp] lemma embed_put (s : Finset G) (i j : Level) (b : K G) (hb : b ∈ Span s i j) :
    embed s (put s i j b hb) = Matrix.single i j b := rfl

def T (s : Finset G) : Table s :=
  ⟨Matrix.of fun _ _ => U,fun i j => plain s i j e_u⟩

@[simp] lemma embed_T (s : Finset G) (i j : Level) : embed s (T s) i j=U := rfl

def E (s : Finset G) (i : Level) := put s i i 1 (identity s i)
def J (s : Finset G) (i j : Level) := put s i j U (plain s i j e_u)
def dye (s : Finset G) (i : Level) (c : Color) := put s i i (H c) (plain s i i (e_h c))
def mist (s : Finset G) (i j : Level) (r : Flavor) :=
  put s i j (noise r) (plain s i j (e_noise r))

theorem E_total (s : Finset G) : ∑ i, E s i = 1 := by
  apply embed_inj s
  rw [map_sum,map_one]
  exact Matrix.sum_single_one

theorem J_total (s : Finset G) : ∑ i, ∑ j, J s i j = T s := by
  apply embed_inj s
  simp only [map_sum,J,embed_put]
  exact Matrix.sum_sum_single (fun _ _ => U)

theorem E_tiny (s : Finset G) (i : Level) : E s i ≤ 1 := by
  rw [←E_total s]
  exact Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i)

theorem J_tiny (s : Finset G) (i j : Level) : J s i j ≤ T s := by
  rw [←J_total s]
  calc
    J s i j ≤ ∑ k, J s i k :=
      Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j)
    _ ≤ _ := Finset.single_le_sum (f:=fun r => ∑ k, J s r k) (fun _ _ => zero_le) (Finset.mem_univ i)

theorem E_cover (s : Finset G) (i : Level) : E s i ≤ ∑ c, dye s i c := by
  refine ⟨put s i i hole (gap s i),?_⟩
  apply embed_inj s
  rw [map_sum,map_add,E,embed_put,embed_put,←Matrix.single_add,←sum_H]
  exact (map_sum (Matrix.singleAddMonoidHom i i) H Finset.univ).symm

def layer (s : Finset G) (i : Level) : Layer (Table s) where
  E := E s i
  H := dye s i
  sq := by
    apply embed_inj s
    rw [map_mul,E,embed_put,Matrix.single_mul_single_same,one_mul]
  tiny := E_tiny s i
  cover := E_cover s i

theorem missing (s : Finset G) (i : Level) (c d : Color) :
    ∃ r : Flavor, dye s i c * mist s i i r * dye s i d = 0 := by
  obtain ⟨r,hr⟩ := miss (G:=G) c d
  refine ⟨r,?_⟩
  apply embed_inj s
  simp only [map_mul,map_zero,dye,mist,embed_put,Matrix.single_mul_single_same,hr,Matrix.single_zero]

def go {s : Finset G} {i j : Level} {g : G} (h : i < j) (hg : g ∈ s) :=
  put s i j (perm g) (forward s h hg)

variable {s : Finset G} {i j : Level} {g : G} (h : i < j) (hg : g ∈ s)

theorem go_all : go h hg * T s = E s i * T s := by
  apply embed_inj s
  simp only [map_mul,go,E,embed_put]
  apply Matrix.ext
  intro c d
  by_cases e : c=i
  · subst c
    rw [Matrix.single_mul_apply_same,Matrix.single_mul_apply_same,
      embed_T,embed_T,one_mul,(act_coarse e_u g).1]
  rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ e,Matrix.single_mul_apply_of_ne _ _ _ _ _ e]

theorem all_go : T s * go h hg = T s * E s j := by
  apply embed_inj s
  simp only [map_mul,go,E,embed_put]
  apply Matrix.ext
  intro c d
  by_cases e : d=j
  · subst d
    rw [Matrix.mul_single_apply_same,Matrix.mul_single_apply_same,
      embed_T,embed_T,mul_one,(act_coarse e_u g).2]
  rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ e,Matrix.mul_single_apply_of_ne _ _ _ _ _ e]

end
#print axioms E_tiny
#print axioms J_tiny
#print axioms E_cover
#print axioms layer
#print axioms missing
#print axioms go_all
#print axioms all_go
end MonusDecision.Block
