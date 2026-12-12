import Checks

/-! Executable finite reduction relative to a caller-supplied Boolean
test on unmarked raw tables. The bound is intentionally not evaluated. -/
namespace MonusDecision
open Block
universe u v w z
variable {A : Type w} {B : Type z}
namespace Test
variable {S : Type v} [Semiring S] [LE S]
variable (P : Square A B) (T : S) (i j k : Layer S) (L R : B → S) (D : A → S)

def Fields :=
  (∀ x, Nonempty (Arrow T i j (L x))) ∧
  (∀ x, Nonempty (Arrow T j k (R x))) ∧
  (∀ x, Nonempty (Arrow T i k (D x))) ∧
  (∀ x y, L x * R y = D (P.op x y)) ∧
  (∀ x y, T+D x=T+D y → x=y)

theorem mark_iff : Nonempty (Mark P S) ↔
    ∃ (t : S) (a b c : Layer S) (l r : B → S) (d : A → S), Fields P t a b c l r d := by
  constructor
  · rintro ⟨m⟩
    exact ⟨m.T,m.i,m.j,m.k,m.L,m.R,m.D,fun x => ⟨m.left x⟩,fun x => ⟨m.right x⟩,
      fun x => ⟨m.direct x⟩,m.product,fun _ _ e => m.distinguish e⟩
  · rintro ⟨t,a,b,c,l,r,d,p,q,g,f,h⟩
    exact ⟨⟨t,a,b,c,l,r,d,fun x => Classical.choice (p x),fun x => Classical.choice (q x),
      fun x => Classical.choice (g x),f,fun {_ _} => h _ _⟩⟩

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable [Fintype S] [DecidableEq S] [DecidableLE S]

instance fields : Decidable (Fields P T i j k L R D) := by
  unfold Fields; infer_instance

instance marks : Decidable (Nonempty (Mark P S)) :=
  decidable_of_iff' _ (mark_iff (S:=S) P)

end Test

abbrev Oracle := (n : ℕ) → Raw n → Bool

/-- Oracle correctness is required only for lawful input tables. -/
def Correct (q : Prop) (test : Oracle) : Prop :=
  ∀ (n : ℕ) (r : Raw n) [r.Laws], test n r = true ↔ Target.{u,0} r.Cell q

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
variable (P : Square A B) (test : Oracle)

def ask {k : ℕ} (d : Data k) : Bool :=
  if _h : d.2.Laws then
    if Nonempty (Mark P d.2.Cell) then test d.1.val d.2 else false
  else false

def scan (k : ℕ) : Bool := decide (∃ d : Data k, ask P test d = true)
def search : Bool := scan P test (bound (Fintype.card A))

variable {q : Prop} (h : Correct.{u} q test)
include h

theorem ask_iff {k : ℕ} (d : Data k) : ask P test d = true ↔ Pass.{u,w,z} P q d := by
  unfold ask Pass
  by_cases l : d.2.Laws
  · rw [dif_pos l]
    constructor
    · split
      · next m => exact fun t => ⟨l,m,(h _ _).mp t⟩
      · simp
    · rintro ⟨_,m,t⟩
      rw [if_pos m]
      exact (h _ _).mpr t
  · rw [dif_neg l]
    constructor
    · simp
    · rintro ⟨w,_⟩; exact (l w).elim

theorem search_correct : search P test = true ↔ Rep.{u,w,z} P q := by
  unfold search scan
  rw [decide_eq_true_eq,oracle_iff]
  exact exists_congr fun d => ask_iff P test h d

#print axioms Test.mark_iff
#print axioms ask_iff
#print axioms search_correct
end MonusDecision
