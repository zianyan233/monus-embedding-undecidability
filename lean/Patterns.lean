import Colors
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u
variable {G : Type u}

/-- A color relation, optionally with its diagonal removed. -/
def field (s : Shade) (cut : Bool) : K G :=
  ⟨fun x y => if cut = true ∧ x=y then 0 else s x.col y.col⟩

def mix (s t : Shade) : Shade :=
  fun c d => if ∃ k, s c k ≠ 0 ∧ t k d ≠ 0 then Digit.hi else 0

theorem field_mul (s t : Shade) (p q : Bool) :
    (field s p : K G) * field t q = paint (mix s t) := by
  apply Kernel.ext
  intro x z
  change _ = mix s t x.col z.col
  unfold mix
  split
  · next h =>
    obtain ⟨c,hc,kc⟩ := h
    obtain ⟨i,j,ij,ic,jc,xi,xj,iz,jz⟩ := many_in x z c
    apply Kernel.times2 _ _ x z i j ij <;> simp [field,ic,jc,xi,xj,iz,jz,hc,kc]
  · next h =>
    rw [Kernel.product,Digit.zero_iff]
    intro i
    by_cases a : s x.col i.col = 0
    · simp [field,a]
    · have b : t i.col z.col = 0 := by
        by_contra n; exact h ⟨_,a,n⟩
      simp [field,b]

def same : Shade := fun c d => if c=d then 1 else 0
theorem hole_field : (hole : K G) = field same true := by
  apply Kernel.ext
  intro x y
  by_cases e : x=y
  · simp [hole,field,e]
  · simp [hole,field,e,same]

theorem paint_field (s : Shade) : (paint s : K G) = field s false := by
  apply Kernel.ext
  intro x y
  simp [paint,field]

theorem coarse_holes : Coarse ((hole : K G)*hole) := by
  rw [hole_field,field_mul]
  exact coarse_paint _

theorem coarse_times {a b : K G} (h : Coarse a) (k : Coarse b) : Coarse (a*b) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := k
  rw [paint_field,paint_field,field_mul]
  exact coarse_paint _

theorem hole_paint (s : Shade) :
    (hole : K G)*paint s=paint (mix same s) ∧
    (paint s : K G)*hole=paint (mix same s) := by
  have e : mix s same = mix same s := by
    funext c d
    have iff : (∃ k, s c k ≠ 0 ∧ same k d ≠ 0) ↔
        ∃ k, same c k ≠ 0 ∧ s k d ≠ 0 := by
      constructor
      · rintro ⟨k,a,b⟩
        have kd : k=d := by by_contra n; exact b (by simp [same,n])
        subst k
        exact ⟨c,by simp [same],a⟩
      · rintro ⟨k,a,b⟩
        have ck : c=k := by by_contra n; exact a (by simp [same,n])
        subst k
        exact ⟨d,b,by simp [same]⟩
    simp only [mix,iff]
  rw [hole_field,paint_field s,field_mul,field_mul,e]
  exact ⟨rfl,rfl⟩

theorem hole_coarse {a : K G} (h : Coarse a) :
    Coarse (hole*a) ∧ Coarse (a*hole) ∧ hole*a=a*hole := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨l,r⟩ := hole_paint (G:=G) s
  rw [l,r]
  exact ⟨coarse_paint _,coarse_paint _,rfl⟩

theorem noise_two (r s : Flavor) : (noise r : K G)*noise s=all2 := by
  apply Kernel.ext
  intro x z
  obtain ⟨c,h,k⟩ := full r s x.col z.col
  obtain ⟨i,j,ij,ic,jc,_⟩ := many_in x z c
  apply Kernel.times2 _ _ x z i j ij <;> simp [noise_val,ic,jc,h,k]

theorem all2_absorb (a : K G) : a+all2=all2 :=
  Kernel.ext fun _ _ => Digit.add_hi _

theorem coarse_masks (r s : Flavor) : Coarse ((mask r : K G)*mask s) := by
  unfold mask
  rw [add_mul,mul_add (noise r),noise_two,all2_absorb,all2_absorb]
  exact ⟨_,rfl⟩

theorem mask_hole (r : Flavor) : (mask r : K G)*hole=hole*mask r := by
  unfold mask
  rw [add_mul,mul_add,one_mul,mul_one,(hole_coarse (e_noise r)).2.2]

theorem miss (c d : Color) :
    ∃ r : Flavor, (H c : K G)*noise r*H d=0 := by
  obtain ⟨r,h⟩ := split_color c d
  refine ⟨r,?_⟩
  apply Kernel.ext
  intro x z
  rw [Kernel.product,Kernel.zero,Digit.zero_iff]
  intro y
  by_cases hy : y.col=d
  · apply (Digit.mul_zero_iff _ _).mpr
    left
    rw [Kernel.product,Digit.zero_iff]
    intro j
    by_cases hj : j.col=c
    · simp [noise_val,hj,hy,h]
    · simp [H,paint,hj]
  · simp [H,paint,hy]

end
#print axioms field_mul
#print axioms coarse_masks
#print axioms miss
end MonusDecision.Block
