import Oracle

/-! The pre-oracle tests run on finite domains. All instances for this
search use explicit enumerations and equality, not classical choice. -/
namespace MonusDecision
namespace Raw
variable {n : ℕ}

instance tables : Fintype (Raw n) :=
  Fintype.ofEquiv (Fin n × Fin n × (Fin n → Fin n → Fin n) × (Fin n → Fin n → Fin n))
    { toFun := fun x => ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩
      invFun := fun r => (r.z,r.e,r.add,r.mul)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable (r : Raw n)

instance : DecidableLE (Cell r) :=
  fun a b => inferInstanceAs (Decidable (∃ c, b=a+c))

def checkData : Prop :=
  (∀ a : Cell r, 0+a=a) ∧
  (∀ a : Cell r, a+0=a) ∧
  (∀ a b : Cell r, a+b=b+a) ∧
  (∀ a b c : Cell r, a+b+c=a+(b+c)) ∧
  (∀ a : Cell r, 0*a=0) ∧
  (∀ a : Cell r, a*0=0) ∧
  (∀ a : Cell r, 1*a=a) ∧
  (∀ a : Cell r, a*1=a) ∧
  (∀ a b c : Cell r, a*b*c=a*(b*c)) ∧
  (∀ a b c : Cell r, a*(b+c)=a*b+a*c) ∧
  (∀ a b c : Cell r, (a+b)*c=a*c+b*c) ∧
  (∀ a b : Cell r, a ≤ b → b ≤ a → a=b) ∧
  (∀ a : Cell r, a+a+a=a+a)

instance : Decidable (checkData r) := by unfold checkData; infer_instance

theorem laws_iff : Laws r ↔ checkData r := by
  constructor
  · intro l
    exact ⟨l.za,l.az,l.ac,l.aa,l.zm,l.mz,l.em,l.me,l.ma,l.dl,l.dr,l.anti,l.cap⟩
  · rintro ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩
    exact ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12⟩

instance : Decidable (Laws r) := decidable_of_iff' (checkData r) (laws_iff r)
end Raw

universe u
namespace Test
variable {S : Type u} [Semiring S] [LE S]

abbrev Paint (S : Type u) := S × (Fin 13 → S)
def Fits (x : Paint S) := x.1*x.1=x.1 ∧ x.1 ≤ 1 ∧ x.1 ≤ ∑ c, x.2 c
instance [DecidableLE S] [DecidableEq S] (x : Paint S) : Decidable (Fits x) := by
  unfold Fits; infer_instance

def readLayer : {x : Paint S // Fits x} ≃ Layer S where
  toFun x := ⟨x.1.1,x.1.2,x.2.1,x.2.2.1,x.2.2.2⟩
  invFun i := ⟨(i.E,i.H),i.sq,i.tiny,i.cover⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance layers [Fintype S] [DecidableLE S] [DecidableEq S] : Fintype (Layer S) :=
  Fintype.ofEquiv _ readLayer

variable (T : S) (i j : Layer S) (a : S)

/-- The five auxiliary fields have no cardinality beyond that of
the input table and the two noise choices. -/
def FitsArrow (J Z : S) (M N R : Fin 2 → S) :=
  i.E*a=a ∧ a*j.E=a ∧ a*T=i.E*T ∧ T*a=T*j.E ∧
  j.E*J*i.E=J ∧ j.E*Z*i.E=Z ∧ a*J=a*Z+i.E ∧ J*a=Z*a+j.E ∧
  a*Z ≤ T ∧ Z*a ≤ T ∧ (∀ t, J ≤ Z+M t) ∧
  (∀ t, a*M t=i.E+N t) ∧ (∀ t, M t*a=j.E+R t) ∧
  (∀ c d, ∃ t, i.H c*N t*i.H d=0) ∧
  (∀ c d, ∃ t, j.H c*R t*j.H d=0)

instance [DecidableLE S] [DecidableEq S] (J Z : S) (M N R : Fin 2 → S) :
    Decidable (FitsArrow T i j a J Z M N R) := by
  unfold FitsArrow; infer_instance

theorem arrow_iff : Nonempty (Arrow T i j a) ↔
    ∃ J Z M N R, FitsArrow T i j a J Z M N R := by
  constructor
  · rintro ⟨p⟩
    exact ⟨p.J,p.Z,p.M,p.N,p.P,p.l,p.r,p.allL,p.allR,p.typeJ,p.typeZ,
      p.gapL,p.gapR,p.slackL,p.slackR,p.upper,p.noiseL,p.noiseR,p.missL,p.missR⟩
  · rintro ⟨J,Z,M,N,R,b,c,d,e,f,g,h,k,l,m,n,o,p,q,r⟩
    exact ⟨⟨J,Z,M,N,R,b,c,d,e,f,g,h,k,l,m,n,o,p,q,r⟩⟩

instance arrows [Fintype S] [DecidableLE S] [DecidableEq S] :
    Decidable (Nonempty (Arrow T i j a)) :=
  decidable_of_iff' _ (arrow_iff T i j a)

end Test
#print axioms Raw.laws_iff
#print axioms Test.readLayer
#print axioms Test.arrow_iff
end MonusDecision
