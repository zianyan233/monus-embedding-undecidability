import Hidden
import Mathlib.GroupTheory.Perm.Basic

/-! Use points T+x instead of quotient notation. The existence of a
sparse representative x is part of the definition. No cancellation
nor additive idempotence of the background T is used. -/
namespace MonusDecision
universe u
variable {S : Type u} [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]
variable {T x y a b : S} {i j k : Layer S}

def Sparse (T x : S) := x*T ≤ T ∧ T*x ≤ T

theorem Sparse.subunit (T : S) (h : a ≤ 1) : Sparse T a :=
  ⟨(rightMono h T).trans_eq (one_mul T),(leftMono T h).trans_eq (mul_one T)⟩

theorem Sparse.mul (ha : Sparse T a) (hb : Sparse T b) : Sparse T (a*b) := by
  constructor
  · rw [mul_assoc]; exact (leftMono _ hb.1).trans ha.1
  · rw [←mul_assoc]; exact (rightMono ha.2 _).trans hb.2

lemma bg_eq {x y v t : S} (h : v+x = v+y) (hv : v ≤ t) : t+x=t+y :=
  le_antisymm (add_background h.le hv) (add_background h.ge hv)

theorem Sparse.left (ha : Sparse T a) (h : T+x=T+y) : T+a*x=T+a*y := by
  apply bg_eq _ ha.1
  rw [←mul_add,←mul_add,h]

theorem Sparse.right (ha : Sparse T a) (h : T+x=T+y) : T+x*a=T+y*a := by
  apply bg_eq _ ha.2
  rw [←add_mul,←add_mul,h]

theorem Arrow.sparse (p : Arrow T i j a) : Sparse T a := by
  constructor
  · rw [p.allL]; exact (Sparse.subunit T i.tiny).1
  · rw [p.allR]; exact (Sparse.subunit T j.tiny).2

variable [Sub S] [OrderedSub S]

theorem Arrow.hidden_sparse (p : Arrow T i j a) : Sparse T p.hidden := by
  constructor
  · calc
      p.hidden*T = p.hidden*(i.E*T) := by rw [←mul_assoc,p.hidden_r]
      _ = p.hidden*a*T := by rw [←p.allL,mul_assoc]
      _ ≤ j.E*T := rightMono p.hardR T
      _ ≤ T := (Sparse.subunit T j.tiny).1
  · calc
      T*p.hidden = T*j.E*p.hidden := by rw [mul_assoc,p.hidden_l]
      _ = T*(a*p.hidden) := by rw [←p.allR,mul_assoc]
      _ ≤ T*i.E := leftMono T p.hardL
      _ ≤ T := (Sparse.subunit T i.tiny).2

/-- The class of x is implemented by its background translate T+x. -/
def Point (T : S) (i : Layer S) := {v : S // ∃ x, Sparse T x ∧ i.E*x=x ∧ T+x=v}

namespace Point
section
omit [Sub S] [OrderedSub S] [CanonicallyOrderedAdd S]

def make (T : S) (i : Layer S) (x : S) (hx : Sparse T x) (hi : i.E*x=x) : Point T i :=
  ⟨T+x,x,hx,hi,rfl⟩

noncomputable def rep (w : Point T i) : S := Classical.choose w.property

theorem spec (w : Point T i) :
    Sparse T w.rep ∧ i.E*w.rep=w.rep ∧ T+w.rep=w.val :=
  Classical.choose_spec w.property
end

omit [Sub S] [OrderedSub S] in
def base (T : S) (i : Layer S) : Point T i := make T i i.E (Sparse.subunit T i.tiny) i.sq

omit [Sub S] [OrderedSub S] in
noncomputable def act (ha : Sparse T a) (ht : i.E*a=a) (w : Point T j) : Point T i :=
  make T i (a*w.rep) (ha.mul w.spec.1) (by rw [←mul_assoc,ht])

omit [Sub S] [OrderedSub S] in
theorem act_formula (ha : Sparse T a) (ht : i.E*a=a) (w : Point T j)
    {x : S} (hw : T+x=w.val) :
    (act ha ht w).val = T+a*x :=
  ha.left (w.spec.2.2.trans hw.symm)

omit [Sub S] [OrderedSub S] in
theorem two (ha : Sparse T a) (ht : i.E*a=a) (hb : Sparse T b) (hu : j.E*b=b)
    (w : Point T k) :
    (act ha ht (act hb hu w)).val = T+(a*b)*w.rep := by
  rw [act_formula ha ht _ (x:=b*w.rep) rfl, mul_assoc]

omit [Sub S] [OrderedSub S] in
theorem undo (ha : Sparse T a) (ht : i.E*a=a) (hb : Sparse T b) (hu : j.E*b=b)
    (h : T+a*b=T+i.E) (w : Point T i) : act ha ht (act hb hu w)=w := by
  apply Subtype.ext
  rw [two,w.spec.1.right h,w.spec.2.1,w.spec.2.2]

end Point

namespace Arrow

noncomputable def bij (p : Arrow T i j a) : Point T j ≃ Point T i where
  toFun := Point.act p.sparse p.l
  invFun := Point.act p.hidden_sparse p.hidden_l
  left_inv := Point.undo p.hidden_sparse p.hidden_l p.sparse p.l p.cancelR
  right_inv := Point.undo p.sparse p.l p.hidden_sparse p.hidden_l p.cancelL

theorem value (p : Arrow T i j a) : (p.bij (Point.base T j)).val = T+a := by
  change (Point.act p.sparse p.l (Point.base T j)).val = _
  rw [Point.act_formula p.sparse p.l _ (x:=j.E) rfl,p.r]

theorem compose (p : Arrow T i j a) (q : Arrow T j k b) {c : S}
    (r : Arrow T i k c) (h : a*b=c) (w : Point T k) :
    p.bij (q.bij w) = r.bij w := by
  apply Subtype.ext
  exact (Point.two p.sparse p.l q.sparse q.l w).trans (congrArg (fun z => T+z*w.rep) h)

end Arrow

#print axioms Sparse.mul
#print axioms Sparse.left
#print axioms Sparse.right
#print axioms Arrow.hidden_sparse
#print axioms Point.undo
#print axioms Arrow.bij
#print axioms Arrow.value
#print axioms Arrow.compose
end MonusDecision
