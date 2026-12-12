import Pool
import Mathlib.Data.Matrix.Basis

/-! A finite subsemiring of the full three-by-three kernel algebra.
Its order is the genuine internal natural order, not the ambient one. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u v

abbrev Ambient (G : Type u) := Matrix Level Level (K G)
variable {G : Type u} [Group G]

def source (s : Finset G) : Subsemiring (Ambient G) where
  carrier := {a | ∀ i j, a i j ∈ Span s i j}
  zero_mem' i j := (Span s i j).zero_mem
  add_mem' {a b} ha hb i j := (Span s i j).add_mem (ha i j) (hb i j)
  one_mem' i j := by
    rw [Matrix.one_apply]
    by_cases h : i=j
    · subst j; rw [if_pos rfl]; exact identity s i
    · rw [if_neg h]; exact (Span s i j).zero_mem
  mul_mem' {a b} ha hb i j := by
    rw [Matrix.mul_apply]
    exact (Span s i j).sum_mem fun k _ => span_times (ha i k) (hb k j)

abbrev Table (s : Finset G) := ↥(source s)

variable {s : Finset G}

def embed (s : Finset G) := (source s).subtype

theorem embed_inj (s : Finset G) : Function.Injective (embed s) :=
  fun {_ _} h => Subtype.ext h

theorem natural_anti {x y : Table s} (h : ∃ a, y=x+a) (k : ∃ b, x=y+b) : x=y := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  apply embed_inj
  apply Matrix.ext
  intro i j
  apply le_antisymm
  · rw [ha,map_add,Matrix.add_apply]
    exact le_self_add
  · rw [hb,map_add,Matrix.add_apply]
    exact le_self_add

instance tableOrder (s : Finset G) : PartialOrder (Table s) where
  le x y := ∃ a, y=x+a
  le_refl x := ⟨0,(add_zero x).symm⟩
  le_trans x y z := by
    rintro ⟨a,rfl⟩ ⟨b,rfl⟩
    exact ⟨a+b,add_assoc _ _ _⟩
  le_antisymm _ _ h k := natural_anti h k

instance tableNatural (s : Finset G) : CanonicallyOrderedAdd (Table s) where
  le_self_add _ b := ⟨b,rfl⟩
  le_add_self a b := ⟨b,add_comm b a⟩
  exists_add_of_le := fun {_ _} h => h

def restrict (s : Finset G) (e : 1 ∈ s) (x : Table s) :
    Level → Level → ↥(combos s) := fun i j => ⟨x.val i j,combos_mem e (i:=i) (j:=j) (x.property i j)⟩

theorem restrict_inj (s : Finset G) (e : 1 ∈ s) : Function.Injective (restrict s e) := by
  intro x y h
  exact Subtype.ext (Matrix.ext fun i j => congrArg Subtype.val
    (congrFun (congrFun h i) j))

@[instance_reducible] def finiteTable (s : Finset G) (e : 1 ∈ s) : Fintype (Table s) :=
  Fintype.ofInjective (restrict s e) (restrict_inj s e)

def bound (n : ℕ) := ((3 ^ words (n+n+1))^3)^3

theorem table_size (s : Finset G) (e : 1 ∈ s) {n : ℕ} (h : s.card ≤ n+n+1)
    [Fintype (Table s)] : Fintype.card (Table s) ≤ bound n := by
  refine (Fintype.card_le_of_injective _ (restrict_inj s e)).trans ?_
  unfold bound
  rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_coe,
    show Fintype.card Level=3 by decide]
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_left
  apply (combos_size s).trans
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (Nat.mul_le_mul_right 13 (Nat.pow_le_pow_left h 8)) _)

section Target
omit [Group G]

/-- Use explicit pointwise order on the ambient matrix semiring. The
corresponding order on its subsemiring has already been defined. -/
@[instance_reducible] def ambientOrder (G : Type u) : PartialOrder (Ambient G) where
  le a b := ∀ i j, a i j ≤ b i j
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k i j := (h i j).trans (k i j)
  le_antisymm _ _ h k := Matrix.ext fun i j => le_antisymm (h i j) (k i j)

attribute [local instance] ambientOrder

theorem ambientNatural (G : Type u) : CanonicallyOrderedAdd (Ambient G) where
  le_self_add _ _ _ _ := le_self_add
  le_add_self _ _ _ _ := le_add_self
  exists_add_of_le := by
    intro a b h
    exact ⟨b-a,Matrix.ext fun i j => (add_tsub_cancel_of_le (h i j)).symm⟩

attribute [local instance] ambientNatural

theorem ambientMonus (G : Type u) : OrderedSub (Ambient G) where
  tsub_le_iff_right _ _ _ :=
    ⟨fun h i j => tsub_le_iff_right.mp (h i j),
     fun h i j => tsub_le_iff_right.mpr (h i j)⟩

end Target

end
#print axioms source
#print axioms tableNatural
#print axioms table_size
#print axioms ambientMonus
end MonusDecision.Block
