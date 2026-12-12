import Transfer
import Mathlib.GroupTheory.OrderOfElement

/-! A concrete square, using the relation of BS(2,3), and the
resulting finite source which needs an infinite target. -/
namespace MonusDecision.Example
open scoped Classical
noncomputable section

abbrev Carrier := ℤ × ℤ
abbrev GroupOfMaps := Equiv.Perm Carrier

def a : GroupOfMaps where
  toFun p := (p.1+1,p.2)
  invFun p := (p.1-1,p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

def t : GroupOfMaps where
  toFun p := (3*(p.1/2) + (2*p.2+p.1%2)%3, (2*p.2+p.1%2)/3)
  invFun p := (2*(p.1/3) + (3*p.2+p.1%3)%2, (3*p.2+p.1%3)/2)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv p := by ext <;> dsimp <;> omega

def g : GroupOfMaps := t*a*t⁻¹

theorem conjugacy : t*(a*a) = (a*a*a)*t := by
  apply Equiv.Perm.ext
  rintro ⟨x,y⟩
  simp only [Equiv.Perm.mul_apply,a,t,Equiv.coe_fn_mk]
  exact Prod.ext (by dsimp;omega) (by dsimp;omega)

theorem gt : g*t = t*a := by rw [g,inv_mul_cancel_right]

theorem fail : g*a ≠ a*g := by
  intro h
  have e := congrArg (fun f : GroupOfMaps => (f (0,0)).1) h
  change (3 : ℤ) = 2 at e
  contradiction

theorem finite_commutes {K : Type*} [Group K] [Finite K]
    (x y z : K) (h : z*(x*x) = (x*x*x)*z) (k : y*z=z*x) :
    y*x=x*y := by
  have sq : y^2=x^3 := by
    apply mul_right_cancel (b:=z)
    rw [pow_two,mul_assoc,k,←mul_assoc,k,mul_assoc,h]
    simp [pow_succ]
  have inter (n : ℕ) : y^n*z=z*x^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,mul_assoc,k,←mul_assoc,ih,mul_assoc,pow_succ]
  have hx := pow_orderOf_eq_one x
  have hy : y^orderOf x = 1 := by
    apply mul_right_cancel (b:=z)
    rw [inter,hx,mul_one,one_mul]
  have p := orderOf_pos x
  let q := orderOf x / 2
  have odd : orderOf x = 2*q+1 := by
    by_contra bad
    have half : 2*q = orderOf x := by dsimp [q] at *; omega
    have u : x^q=1 := by
      calc
        x^q = x^orderOf x * x^q := by rw [hx,one_mul]
        _ = x^(3*q) := by rw [←pow_add]; congr 1;omega
        _ = y^orderOf x := by rw [pow_mul,←sq,←pow_mul,half]
        _ = 1 := hy
    have m := orderOf_le_of_pow_eq_one (by omega : 0<q) u
    omega
  have r : y = (x^3)^(q+1) := by
    rw [←sq,←pow_mul,show 2*(q+1) = orderOf x+1 by omega,pow_succ,hy,one_mul]
  rw [r]
  exact (((Commute.refl x).pow_left 3).pow_left (q+1)).eq

def generators : Finset GroupOfMaps := {1,a,a*a,a*a*a,t,g}
abbrev B := ↥generators
def image (p : B × B) := p.1.val * p.2.val
abbrev A := ↥(Set.range image)

instance : Fintype A := Fintype.ofFinite A

def e : B := ⟨1,by simp [generators]⟩
def op (x y : B) : A := ⟨x.val*y.val, (x,y),rfl⟩

def square : Square A B where
  inc := op e
  e := e
  op := op
  left _ := rfl
  right x := Subtype.ext (show x.val * 1=1 * x.val by simp)

theorem inc_val (x : B) : (square.inc x).val=x.val := one_mul x.val

theorem exists_rep : Rep.{0,0,0} square False := by
  refine ⟨GroupOfMaps,inferInstance,Subtype.val,False.elim,Subtype.val_injective,?_⟩
  intro x y
  rw [inc_val,inc_val]
  rfl

theorem not_finite_rep : ¬ Rep.{0,0,0} square True := by
  rintro ⟨K,grp,f,fin,inj,mul⟩
  let : Finite K := fin trivial
  let x : B := ⟨a,by simp [generators]⟩
  let y : B := ⟨g,by simp [generators]⟩
  let z : B := ⟨t,by simp [generators]⟩
  let u : B := ⟨a*a,by simp [generators]⟩
  let v : B := ⟨a*a*a,by simp [generators]⟩
  let F := f ∘ square.inc
  have m (p q : B) : f (op p q) = F p * F q := mul p q
  have up : op x x = square.inc u :=
    Subtype.ext ((inc_val u).symm)
  have vp : op u x = square.inc v :=
    Subtype.ext ((inc_val v).symm)
  have iu : F x * F x = F u := (m x x).symm.trans (congrArg f up)
  have iv : F u * F x = F v := (m u x).symm.trans (congrArg f vp)
  have h : F z * (F x*F x) = (F x*F x*F x)*F z := by
    rw [iu,iv,←m,←m]
    exact congrArg f (Subtype.ext conjugacy)
  have k : F y * F z = F z * F x := by
    rw [←m,←m]
    exact congrArg f (Subtype.ext gt)
  have c := finite_commutes (F x) (F y) (F z) h k
  rw [←m,←m] at c
  exact fail (congrArg Subtype.val (inj c))

/-- A single finite naturally ordered semiring has an unrestricted
embedding but no embedding into any finite semiring with monus. -/
theorem infinite_required :
    ∃ (S : Type) (_ : Semiring S) (_ : PartialOrder S) (_ : CanonicallyOrderedAdd S)
       (_ : Fintype S), Fintype.card S ≤ Block.bound (Fintype.card A) ∧
       (∀ x : S, x+x+x=x+x) ∧ Nonempty (Mark square S) ∧
       Target.{0,0} S False ∧ ¬ Target.{0,0} S True := by
  obtain ⟨S,sem,ord,nat,ft,b,u,⟨m⟩,emb⟩ := forward_table square False exists_rep
  exact ⟨S,sem,ord,nat,ft,b,u,⟨m⟩,emb,
    fun h => not_finite_rep (decode_table square True m h)⟩

end
#print axioms conjugacy
#print axioms fail
#print axioms finite_commutes
#print axioms not_finite_rep
#print axioms infinite_required
end MonusDecision.Example
