import Count
namespace MonusDecision
open scoped Classical
universe u

structure Kernel (X : Type u) where
  at' : X → X → Digit

namespace Kernel
variable {X : Type u}

theorem ext {a b : Kernel X} (h : ∀ x y, a.at' x y=b.at' x y) : a=b := by
  cases a
  cases b
  exact congrArg Kernel.mk (funext fun x => funext (h x))

instance : Zero (Kernel X) := ⟨⟨fun _ _ => 0⟩⟩
noncomputable instance : One (Kernel X) := ⟨⟨fun x y => if x=y then 1 else 0⟩⟩
instance : Add (Kernel X) := ⟨fun a b => ⟨fun x y => a.at' x y+b.at' x y⟩⟩
instance : Sub (Kernel X) := ⟨fun a b => ⟨fun x y => a.at' x y-b.at' x y⟩⟩
instance : LE (Kernel X) := ⟨fun a b => ∀ x y, a.at' x y ≤ b.at' x y⟩
noncomputable instance : Mul (Kernel X) :=
  ⟨fun a b => ⟨fun x z => Digit.total fun y => a.at' x y * b.at' y z⟩⟩

@[simp] theorem zero (x y : X) : (0 : Kernel X).at' x y=0 := rfl
@[simp] theorem one (x y : X) : (1 : Kernel X).at' x y=if x=y then 1 else 0 := rfl
@[simp] theorem add (a b : Kernel X) (x y : X) : (a+b).at' x y=a.at' x y+b.at' x y := rfl
theorem product (a b : Kernel X) (x z : X) :
    (a*b).at' x z=Digit.total fun y => a.at' x y*b.at' y z := rfl

theorem assoc (a b c : Kernel X) : a*b*c=a*(b*c) := by
  apply ext
  intro x z
  simp only [product,←Digit.mul_total,←Digit.total_mul,mul_assoc]
  exact Digit.transpose (fun i j => a.at' x j*(b.at' j i*c.at' i z))

instance : AddCommMonoid (Kernel X) where
  nsmul := nsmulRec
  zero_add a := ext fun _ _ => zero_add _
  add_zero a := ext fun _ _ => add_zero _
  add_assoc a b c := ext fun _ _ => add_assoc _ _ _
  add_comm a b := ext fun _ _ => add_comm _ _

noncomputable instance : Monoid (Kernel X) where
  npow := npowRec
  mul_assoc := assoc
  one_mul a := by
    apply ext
    intro x y
    rw [product,Digit.solo _ x]
    · simp
    · intro t ht; simp [Ne.symm ht]
  mul_one a := by
    apply ext
    intro x y
    rw [product,Digit.solo _ y]
    · simp
    · intro t ht; simp [ht]

noncomputable instance : Semiring (Kernel X) where
  natCast := Nat.unaryCast
  zero_mul a := by
    apply ext
    intro x y
    rw [product,zero,Digit.zero_iff]
    simp
  mul_zero a := by
    apply ext
    intro x y
    rw [product,zero,Digit.zero_iff]
    simp
  left_distrib a b c := by
    apply ext
    intro x y
    simp only [product,add,mul_add,Digit.total_plus]
  right_distrib a b c := by
    apply ext
    intro x y
    simp only [product,add,add_mul,Digit.total_plus]

instance : PartialOrder (Kernel X) where
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k x y := (h x y).trans (k x y)
  le_antisymm _ _ h k := ext fun x y => le_antisymm (h x y) (k x y)

instance : CanonicallyOrderedAdd (Kernel X) where
  le_self_add _ _ _ _ := le_self_add
  le_add_self _ _ _ _ := le_add_self
  exists_add_of_le := by
    intro a b h
    exact ⟨b-a,ext fun x y => (add_tsub_cancel_of_le (h x y)).symm⟩

instance : OrderedSub (Kernel X) where
  tsub_le_iff_right _ _ _ :=
    ⟨fun h x y => tsub_le_iff_right.mp (h x y),
     fun h x y => tsub_le_iff_right.mpr (h x y)⟩

theorem twice (a : Kernel X) : a+a+a=a+a := ext fun x y => Digit.add_twice (a.at' x y)

theorem times2 (a b : Kernel X) (x z i j : X)
    (h : i ≠ j) (ai : a.at' x i ≠ 0) (ib : b.at' i z ≠ 0)
    (aj : a.at' x j ≠ 0) (jb : b.at' j z ≠ 0) : (a*b).at' x z = Digit.hi :=
  Digit.many _ i j h (fun h0 => ((Digit.mul_zero_iff _ _).mp h0).elim ai ib)
    (fun h0 => ((Digit.mul_zero_iff _ _).mp h0).elim aj jb)

end Kernel

#print axioms Kernel.assoc
#print axioms Kernel.instSemiring
#print axioms Kernel.instOrderedSub
#print axioms Kernel.times2
end MonusDecision
