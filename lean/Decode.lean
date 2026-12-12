import Sparse

/-! An arbitrary embedding respecting the semiring signature alone
turns the three marked families into a permutation representation of
the specified partial products. -/
namespace MonusDecision
universe u v w z

variable {A : Type w} {B : Type z} {G : Square A B}
variable {S : Type u} [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]
  [Sub S] [OrderedSub S]

namespace Mark
variable (m : Mark G S)

noncomputable def code (u : A) : Equiv.Perm (Point m.T m.j) :=
  ((m.right G.e).bij.symm.trans (m.direct u).bij).trans (m.left G.e).bij.symm

theorem eval (u : A) (z : Point m.T m.j) :
    m.code u z = (m.left G.e).bij.symm ((m.direct u).bij ((m.right G.e).bij.symm z)) :=
  rfl

theorem code_left (s : B) (z : Point m.T m.j) :
    m.code (G.inc s) z = (m.left G.e).bij.symm ((m.left s).bij z) := by
  have h := (m.left s).compose (m.right G.e) (m.direct (G.inc s))
    ((m.product s G.e).trans (congrArg m.D (G.right s))) ((m.right G.e).bij.symm z)
  rw [Equiv.apply_symm_apply] at h
  rw [eval,h]

theorem code_right (s : B) (z : Point m.T m.j) :
    m.code (G.inc s) z = (m.right s).bij ((m.right G.e).bij.symm z) := by
  have h := (m.left G.e).compose (m.right s) (m.direct (G.inc s))
    ((m.product G.e s).trans (congrArg m.D (G.left s))) ((m.right G.e).bij.symm z)
  rw [eval,←h,Equiv.symm_apply_apply]

theorem preserves (s t : B) :
    m.code (G.op s t) = m.code (G.inc s) * m.code (G.inc t) := by
  apply Equiv.Perm.ext
  intro z
  rw [Equiv.Perm.mul_apply,code_left,code_right,eval,
    (m.left s).compose (m.right t) (m.direct (G.op s t)) (m.product s t)]

theorem faithful : Function.Injective m.code := by
  intro x y h
  have e := congrArg (fun z : Equiv.Perm (Point m.T m.j) =>
    z ((m.right G.e).bij (Point.base m.T m.k))) h
  change m.code x _ = m.code y _ at e
  rw [eval,eval,Equiv.symm_apply_apply] at e
  have k := (m.left G.e).bij.symm.injective e
  have d := congrArg (fun z => z.val) k
  rw [(m.direct x).value,(m.direct y).value] at d
  exact m.distinguish d

include m in
/-- This statement already works for any normalized square, with no
cancellation, surjectivity or finiteness hypotheses needed here. -/
theorem extract :
    ∃ (X : Type u) (f : A → Equiv.Perm X), Function.Injective f ∧
      ∀ s t, f (G.op s t) = f (G.inc s) * f (G.inc t) :=
  ⟨Point m.T m.j,m.code,m.faithful,m.preserves⟩

end Mark

/-- In the source the order has to be natural, but a subtraction
operation is neither present nor implicitly required to be preserved. -/
theorem recover {U : Type v} [Semiring U] [PartialOrder U] [CanonicallyOrderedAdd U]
    (m : Mark G U) (f : U →+* S) (hf : Function.Injective f) :
    ∃ (X : Type u) (g : A → Equiv.Perm X), Function.Injective g ∧
      ∀ s t, g (G.op s t) = g (G.inc s) * g (G.inc t) :=
  (m.lift f hf).extract

#print axioms Mark.code_left
#print axioms Mark.code_right
#print axioms Mark.preserves
#print axioms Mark.faithful
#print axioms Mark.extract
#print axioms recover
end MonusDecision
