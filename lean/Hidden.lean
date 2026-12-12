import Diagram

/-! The dense color blocks cover their layer but need not supply its
diagonal color cuts. Riesz decomposition in the *target* lets us apply
one of two noise estimates to each pair of summands separately. -/
namespace MonusDecision
universe u
variable {S : Type u} [Semiring S] [PartialOrder S] [CanonicallyOrderedAdd S]

lemma rightMono {x y : S} (h : x ≤ y) (a : S) : x*a ≤ y*a := by
  obtain ⟨c,rfl⟩ := exists_add_of_le h
  rw [add_mul]
  exact le_self_add

lemma leftMono (a : S) {x y : S} (h : x ≤ y) : a*x ≤ a*y := by
  obtain ⟨c,rfl⟩ := exists_add_of_le h
  rw [mul_add]
  exact le_self_add

lemma add_background {x y v t : S} (h : v+x ≤ v+y) (hv : v ≤ t) : t+x ≤ t+y := by
  obtain ⟨c,rfl⟩ := exists_add_of_le hv
  rw [add_right_comm v c x,add_right_comm v c y]
  exact add_le_add h le_rfl

variable [Sub S] [OrderedSub S]

lemma split {x y z : S} (h : x ≤ y+z) : ∃ u v, u ≤ y ∧ v ≤ z ∧ x=u+v := by
  exact ⟨x-(x-y),x-y,tsub_tsub_le,tsub_le_iff_left.mpr h,
    (tsub_add_cancel_of_le tsub_le_self).symm⟩

/-- Extend an additive test from all subelements of the blocks to
every subelement of a sum, without any hypothesis of disjointness. -/
lemma cover_induction {P : S → Prop} {H : Fin 13 → S}
    (base : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (test : ∀ c x, x ≤ H c → P x)
    (s : Finset (Fin 13)) {x : S} (h : x ≤ ∑ c ∈ s, H c) : P x := by
  induction s using Finset.induction_on generalizing x with
  | empty =>
    rw [Finset.sum_empty] at h
    rw [le_antisymm h zero_le]
    exact base
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at h
    obtain ⟨u,v,hu,hv,rfl⟩ := split h
    exact add u v (test a u hu) (ih hv)

theorem strip (i : Layer S) {x : S}
    (h : ∀ c d, ∃ z, x ≤ i.E + z ∧ i.H c*z*i.H d = 0)
    (hl : i.E*x=x) (hr : x*i.E=x) : x ≤ i.E := by
  have bound : i.E*x*i.E ≤ i.E*i.E*i.E := by
    refine cover_induction (P := fun u => u*x*i.E ≤ u*i.E*i.E)
      (by simp) ?_ ?_ Finset.univ i.cover
    · intro u v a b
      simp only [add_mul]
      exact add_le_add a b
    intro c u hu
    refine cover_induction (P := fun v => u*x*v ≤ u*i.E*v)
      (by simp) ?_ ?_ Finset.univ i.cover
    · intro v w a b
      simp only [mul_add]
      exact add_le_add a b
    intro d v hv
    obtain ⟨z,hz,zero⟩ := h c d
    have n : u*z*v ≤ 0 :=
      (rightMono (rightMono hu z) v).trans ((leftMono _ hv).trans_eq zero)
    calc
      u*x*v ≤ u*(i.E+z)*v := rightMono (leftMono u hz) v
      _ = u*i.E*v+u*z*v := by rw [mul_add,add_mul]
      _ ≤ u*i.E*v+0 := add_le_add le_rfl n
      _ = u*i.E*v := add_zero _
  rwa [hl,hr,i.sq,i.sq] at bound

namespace Arrow
variable {T : S} {i j : Layer S} {a : S} (p : Arrow T i j a)

/-- The subidentity factors guarantee that the residual is in the
desired corner, even if the source order is not reflected. -/
def hidden := j.E * (p.J-p.Z) * i.E

omit [OrderedSub S] [CanonicallyOrderedAdd S] in
theorem hidden_l : j.E * p.hidden = p.hidden := by
  unfold hidden
  rw [←mul_assoc,←mul_assoc,j.sq]

omit [OrderedSub S] [CanonicallyOrderedAdd S] in
theorem hidden_r : p.hidden * i.E = p.hidden := by
  unfold hidden
  rw [mul_assoc,i.sq]

theorem fill : p.J ≤ p.Z+p.hidden := by
  calc
    p.J = j.E*p.J*i.E := p.typeJ.symm
    _ ≤ j.E*(p.Z+(p.J-p.Z))*i.E := rightMono (leftMono _ le_add_tsub) _
    _ = p.Z+p.hidden := by rw [mul_add,add_mul,p.typeZ]; rfl

theorem mask (r : Fin 2) : p.hidden ≤ p.M r := by
  calc
    p.hidden ≤ (1:S)*(p.J-p.Z)*i.E := rightMono (rightMono j.tiny _) _
    _ ≤ 1*(p.J-p.Z)*1 := leftMono _ i.tiny
    _ = p.J-p.Z := by rw [one_mul,mul_one]
    _ ≤ p.M r := tsub_le_iff_left.mpr (p.upper r)

theorem hardL : a*p.hidden ≤ i.E := by
  apply strip i
  · intro c d
    obtain ⟨r,h⟩ := p.missL c d
    exact ⟨p.N r,(leftMono _ (p.mask r)).trans_eq (p.noiseL r),h⟩
  · rw [←mul_assoc,p.l]
  · rw [mul_assoc,p.hidden_r]

theorem hardR : p.hidden*a ≤ j.E := by
  apply strip j
  · intro c d
    obtain ⟨r,h⟩ := p.missR c d
    exact ⟨p.P r,(rightMono (p.mask r) _).trans_eq (p.noiseR r),h⟩
  · rw [←mul_assoc,p.hidden_l]
  · rw [mul_assoc,p.r]

theorem cancelL : T + a*p.hidden = T+i.E := by
  refine le_antisymm (add_le_add le_rfl p.hardL) (add_background ?_ p.slackL)
  rw [←p.gapL,←mul_add]
  exact leftMono a p.fill

theorem cancelR : T + p.hidden*a = T+j.E := by
  refine le_antisymm (add_le_add le_rfl p.hardR) (add_background ?_ p.slackR)
  rw [←p.gapR,←add_mul]
  exact rightMono p.fill a

end Arrow

#print axioms split
#print axioms cover_induction
#print axioms strip
#print axioms Arrow.fill
#print axioms Arrow.mask
#print axioms Arrow.hardL
#print axioms Arrow.hardR
#print axioms Arrow.cancelL
#print axioms Arrow.cancelR
end MonusDecision
