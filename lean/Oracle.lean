import Tables
import Mathlib.Data.Finite.Sigma

/-! A literal finite disjunction of unmarked target queries. Tables are
indexed by natural size within a computable bound. Markings are checked
on the input side; no marked constants need be passed to the oracle. -/
namespace MonusDecision
open Block
universe u v w z

abbrev Data (k : ℕ) := (t : Fin (k+1)) × Raw t.val

theorem finite_queries (k : ℕ) : Finite (Data k) := by unfold Data; infer_instance

variable {A : Type w} {B : Type z} (P : Square A B) (q : Prop)

/-- A positive query: valid operations, a finite marking satisfying
the diagram, and an affirmative answer about the *unmarked* carrier. -/
def Pass {k : ℕ} (d : Data k) : Prop :=
  ∃ _ : d.2.Laws, Nonempty (Mark P d.2.Cell) ∧ Target.{u,0} d.2.Cell q

lemma Target.pullback {S : Type v} [Semiring S] {R : Type w} [Semiring R]
    (f : R →+* S) (hf : Function.Injective f)
    (h : Target.{u,v} S q) : Target.{u,w} R q := by
  obtain ⟨C,sem,ord,nat,sub,ms,g,hc,hg⟩ := h
  exact ⟨C,sem,ord,nat,sub,ms,g.comp f,hc,hg.comp hf⟩

/-- This step discards the universe and the concrete carrier of the
finite witness. The target is not required to be small. -/
theorem enumerate [Fintype A] (h : Bounded.{u,w,z} P q) :
    ∃ d : Data (bound (Fintype.card A)), Pass.{u,w,z} P q d := by
  obtain ⟨S,sem,ord,nat,ft,hsize,twice,⟨m⟩,t⟩ := h
  let e := Fintype.equivFin S
  let laws := Raw.encode_laws e twice
  refine ⟨⟨⟨Fintype.card S,Nat.lt_succ_of_le hsize⟩,Raw.encode e⟩,laws,?_,?_⟩
  · exact ⟨m.lift (Raw.renumber e) (Raw.number e).injective⟩
  · exact Target.pullback q (Raw.interpret e) (Raw.number e).symm.injective t

/-- Instantiate q with False for arbitrary targets or True for finite
targets. When B is finite, checking Nonempty (Mark P S) is a bounded
search over field assignments to a diagram of finite size. -/
theorem oracle_iff [Fintype A] :
    Rep.{u,w,z} P q ↔ ∃ d : Data (bound (Fintype.card A)), Pass.{u,w,z} P q d := by
  refine ⟨fun h => enumerate P q (forward_table P q h),?_⟩
  rintro ⟨d,laws,⟨m⟩,h⟩
  exact decode_table P q m h

#print axioms finite_queries
#print axioms Target.pullback
#print axioms enumerate
#print axioms oracle_iff
end MonusDecision
