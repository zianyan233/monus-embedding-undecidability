import Mathlib.Algebra.Order.Sub.Basic
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A finite marked diagram in the original signature. The order on the
source will be its natural order; no order reflection is required. -/
namespace MonusDecision

universe u v w z

structure Layer (S : Type u) [Semiring S] [LE S] where
  E : S
  H : Fin 13 → S
  sq : E*E = E
  tiny : E ≤ 1
  cover : E ≤ ∑ k, H k

structure Arrow {S : Type u} [Semiring S] [LE S] (T : S)
    (i j : Layer S) (a : S) where
  J : S
  Z : S
  M : Fin 2 → S
  N : Fin 2 → S
  P : Fin 2 → S
  l : i.E*a=a
  r : a*j.E=a
  allL : a*T=i.E*T
  allR : T*a=T*j.E
  typeJ : j.E*J*i.E=J
  typeZ : j.E*Z*i.E=Z
  gapL : a*J=a*Z+i.E
  gapR : J*a=Z*a+j.E
  slackL : a*Z ≤ T
  slackR : Z*a ≤ T
  upper : ∀ t, J ≤ Z+M t
  noiseL : ∀ t, a*M t=i.E+N t
  noiseR : ∀ t, M t*a=j.E+P t
  missL : ∀ c d, ∃ t, i.H c*N t*i.H d=0
  missR : ∀ c d, ∃ t, j.H c*P t*j.H d=0

/-- A square partial group has B as its square root, with inclusion
B → A. We only need the two unit laws in the reverse implication. -/
structure Square (A : Type w) (B : Type z) where
  inc : B → A
  e : B
  op : B → B → A
  left : ∀ x, op e x = inc x
  right : ∀ x, op x e = inc x

structure Mark {A : Type w} {B : Type z} (G : Square A B)
    (S : Type u) [Semiring S] [LE S] where
  T : S
  i : Layer S
  j : Layer S
  k : Layer S
  L : B → S
  R : B → S
  D : A → S
  left : ∀ x, Arrow T i j (L x)
  right : ∀ x, Arrow T j k (R x)
  direct : ∀ x, Arrow T i k (D x)
  product : ∀ x y, L x * R y = D (G.op x y)
  distinguish : Function.Injective (fun x => T + D x)

variable {S : Type u} {C : Type v}
  [Semiring S] [Semiring C] [PartialOrder S] [PartialOrder C]
  [CanonicallyOrderedAdd S] [CanonicallyOrderedAdd C]
  {A : Type w} {B : Type z} {G : Square A B}

lemma compare (f : S →+* C) {x y : S} (h : x ≤ y) : f x ≤ f y := by
  obtain ⟨r,rfl⟩ := exists_add_of_le h
  rw [map_add]
  exact le_self_add

def Layer.lift (f : S →+* C) (i : Layer S) : Layer C where
  E := f i.E
  H t := f (i.H t)
  sq := by rw [←map_mul,i.sq]
  tiny := (compare f i.tiny).trans_eq (map_one f)
  cover := (compare f i.cover).trans_eq (map_sum f i.H Finset.univ)

def Arrow.lift (f : S →+* C) {T : S} {i j : Layer S} {a : S} (p : Arrow T i j a) :
    Arrow (f T) (i.lift f) (j.lift f) (f a) where
  J := f p.J
  Z := f p.Z
  M t := f (p.M t)
  N t := f (p.N t)
  P t := f (p.P t)
  l := by change f i.E*f a = _; rw [←map_mul,p.l]
  r := by change f a*f j.E = _; rw [←map_mul,p.r]
  allL := by change _ = f i.E*f T; rw [←map_mul,p.allL,map_mul]
  allR := by change _ = f T*f j.E; rw [←map_mul,p.allR,map_mul]
  typeJ := by change f j.E * f p.J * f i.E = _; rw [←map_mul,←map_mul,p.typeJ]
  typeZ := by change f j.E * f p.Z * f i.E = _; rw [←map_mul,←map_mul,p.typeZ]
  gapL := by change _ = _ + f i.E; rw [←map_mul,p.gapL,map_add,map_mul]
  gapR := by change _ = _ + f j.E; rw [←map_mul,p.gapR,map_add,map_mul]
  slackL := by rw [←map_mul]; exact compare f p.slackL
  slackR := by rw [←map_mul]; exact compare f p.slackR
  upper t := by rw [←map_add]; exact compare f (p.upper t)
  noiseL t := by change _ = f i.E+_; rw [←map_mul,p.noiseL,map_add]
  noiseR t := by change _ = f j.E+_; rw [←map_mul,p.noiseR,map_add]
  missL c d := by
    obtain ⟨t,h⟩ := p.missL c d
    exact ⟨t,by change f (i.H c)*f (p.N t)*f (i.H d)=0; rw [←map_mul,←map_mul,h,map_zero]⟩
  missR c d := by
    obtain ⟨t,h⟩ := p.missR c d
    exact ⟨t,by change f (j.H c)*f (p.P t)*f (j.H d)=0; rw [←map_mul,←map_mul,h,map_zero]⟩

def Mark.lift (f : S →+* C) (inj : Function.Injective f) (m : Mark G S) : Mark G C where
  T := f m.T
  i := m.i.lift f
  j := m.j.lift f
  k := m.k.lift f
  L x := f (m.L x)
  R x := f (m.R x)
  D x := f (m.D x)
  left x := (m.left x).lift f
  right x := (m.right x).lift f
  direct x := (m.direct x).lift f
  product x y := by rw [←map_mul,m.product]
  distinguish := by
    intro x y h
    apply m.distinguish
    apply inj
    simpa only [map_add] using h

#print axioms compare
#print axioms Mark.lift
end MonusDecision
