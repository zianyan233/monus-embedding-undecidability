import Marks
import Decode

/-! The semantic reduction, in both variants. Finite source cardinality
is bounded solely by the size of A, regardless of whether the group is
finite or infinite. The promise 3x = 2x is optional. -/
namespace MonusDecision
open Block
universe u v w z
variable {A : Type w} {B : Type z}

theorem nodes_finite {G : Type u} [Finite G] : Finite (Node G) := by
  apply Finite.of_injective (fun x : Node G => (x.tag,x.copy,x.col))
  rintro ⟨g,i,c⟩ ⟨h,j,d⟩ h
  simpa using h

theorem ambient_finite {G : Type u} [Finite G] : Finite (Ambient G) := by
  let : Finite (Node G) := nodes_finite
  let : Finite (K G) := Finite.of_injective (fun x : K G => x.at')
    (fun _ _ e => Kernel.ext fun i j => congrFun (congrFun e i) j)
  infer_instance

theorem source_twice {G : Type u} [Group G] {s : Finset G} (x : Table s) :
    x+x+x=x+x := by
  apply embed_inj s
  apply Matrix.ext
  intro i j
  simp only [map_add,Matrix.add_apply,Kernel.twice]

def Rep (P : Square A B) (finiteOnly : Prop) : Prop :=
  ∃ (G : Type u) (_ : Group G) (f : A → G), (finiteOnly → Finite G) ∧
    Function.Injective f ∧ ∀ x y, f (P.op x y) = f (P.inc x) * f (P.inc y)

def Target (S : Type v) [Semiring S] (finiteOnly : Prop) : Prop :=
  ∃ (C : Type u) (_ : Semiring C) (_ : PartialOrder C) (_ : CanonicallyOrderedAdd C)
    (_ : Sub C) (_ : OrderedSub C) (f : S →+* C), (finiteOnly → Finite C) ∧ Function.Injective f

def Bounded [Fintype A] (P : Square A B) (finiteOnly : Prop) : Prop :=
  ∃ (S : Type u) (_ : Semiring S) (_ : PartialOrder S) (_ : CanonicallyOrderedAdd S)
    (_ : Fintype S), Fintype.card S ≤ bound (Fintype.card A) ∧
    (∀ x : S, x+x+x=x+x) ∧ Nonempty (Mark P S) ∧ Target.{u,u} S finiteOnly

variable (P : Square A B) (finiteOnly : Prop)

theorem forward_table [Fintype A] (h : Rep.{u,w,z} P finiteOnly) :
    Bounded.{u,w,z} P finiteOnly := by
  classical
  obtain ⟨G,grp,f,hf,inj,op⟩ := h
  let s := palette f
  have e : 1 ∈ s := Finset.mem_insert_self _ _
  let := finiteTable s e
  refine ⟨Table s,inferInstance,inferInstance,inferInstance,inferInstance,
    table_size s e (palette_size f),source_twice,⟨label P f inj op⟩,?_⟩
  let := ambientOrder G
  exact ⟨Ambient G,inferInstance,inferInstance,ambientNatural G,inferInstance,ambientMonus G,
    embed s,fun q => @ambient_finite G (hf q),embed_inj s⟩

theorem decode_table {S : Type v} [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]
    (m : Mark P S) (h : Target.{u,v} S finiteOnly) : Rep.{u,w,z} P finiteOnly := by
  obtain ⟨C,sem,ord,nat,sub,ms,f,fc,inj⟩ := h
  let l := m.lift f inj
  refine ⟨Equiv.Perm (Point l.T l.j),inferInstance,l.code,?_,l.faithful,l.preserves⟩
  intro q
  let : Finite C := fc q
  let : Finite (Point l.T l.j) := by unfold Point; infer_instance
  infer_instance

theorem reduction [Fintype A] :
    Rep.{u,w,z} P finiteOnly ↔ Bounded.{u,w,z} P finiteOnly := by
  refine ⟨forward_table P finiteOnly,?_⟩
  rintro ⟨S,sem,ord,nat,ft,_,_,⟨m⟩,t⟩
  exact decode_table P finiteOnly m t

#print axioms nodes_finite
#print axioms ambient_finite
#print axioms source_twice
#print axioms forward_table
#print axioms decode_table
#print axioms reduction
end MonusDecision
