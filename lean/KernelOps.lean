import Graded

/-! The exact marking identities on a single block. No reverse
permutation is required to belong to the finite source. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u
variable {G : Type u}

def ev (x y : Node G) : K G →+ Digit where
  toFun a := a.at' x y
  map_add' _ _ := rfl
  map_zero' := rfl

theorem sum_H : (∑ c : Color, H c : K G) = 1+hole := by
  apply Kernel.ext
  intro x y
  change ev x y (∑ c : Color, H c) = _
  rw [map_sum,Finset.sum_eq_single x.col]
  · change (if x.col=x.col ∧ y.col=x.col then 1 else 0 : Digit) = _
    rw [Kernel.add,Kernel.one]
    change _ = _ + if x.col=y.col ∧ x≠y then 1 else 0
    by_cases h : x=y
    · subst y; simp
    by_cases c : x.col=y.col
    · simp [h,c]
    · simp [h,c,Ne.symm c]
  · intro c _ h
    change (if x.col=c ∧ y.col=c then 1 else 0 : Digit) = _
    simp [Ne.symm h]
  · simp

variable [Group G]

theorem mark_unique : Function.Injective (fun g : G => U+perm g) := by
  intro g h p
  let x : Node G := ⟨1,0,0⟩
  have k := congrArg (fun a : K G => a.at' x (mov g x)) p
  by_contra n
  have ne : mov h x ≠ mov g x := by
    intro eq
    have e := congrArg Node.tag eq
    simp only [mov,x,one_mul] at e
    exact n e.symm
  change (1 : Digit) + (if mov g x=mov g x then 1 else 0) =
    1 + (if mov h x=mov g x then 1 else 0) at k
  rw [if_pos rfl,if_neg ne] at k
  exact (by decide : (1 : Digit)+1 ≠ 1+0) k

theorem mask_form (g : G) (r : Flavor) : revmask g r = perm g⁻¹+noise r := by
  rw [revmask,token,run_cons,run_nil,mul_one,special,mask,mul_add,mul_one,
    (act_coarse (e_noise r) g⁻¹).1]

theorem plug (g : G) : revhole g + perm g⁻¹ = U := by
  calc
    _ = perm g⁻¹ * (hole+1+off) := by
      rw [revhole,mul_add,mul_add,mul_one,(act_coarse e_off g⁻¹).1,add_right_comm]
    _ = U := by rw [hole_cover,(act_coarse e_u g⁻¹).1]

theorem plug_noisy (g : G) (r : Flavor) : revhole g + revmask g r = U+noise r := by
  rw [mask_form,←add_assoc,plug]

theorem plug_left (g : G) : perm g * revhole g + 1 = U := by
  calc
    _ = perm g * (revhole g + perm g⁻¹) := by rw [mul_add,perm_mul,mul_inv_cancel,perm_one]
    _ = U := by rw [plug,(act_coarse e_u g).1]

theorem plug_right (g : G) : revhole g * perm g + 1 = U := by
  calc
    _ = (revhole g + perm g⁻¹) * perm g := by rw [add_mul,perm_mul,inv_mul_cancel,perm_one]
    _ = U := by rw [plug,(act_coarse e_u g).2]

theorem mask_left (g : G) (r : Flavor) : perm g * revmask g r = 1+noise r := by
  rw [mask_form,mul_add,perm_mul,mul_inv_cancel,perm_one,(act_coarse (e_noise r) g).1]

theorem mask_right (g : G) (r : Flavor) : revmask g r * perm g = 1+noise r := by
  rw [mask_form,add_mul,perm_mul,inv_mul_cancel,perm_one,(act_coarse (e_noise r) g).2]

end
#print axioms sum_H
#print axioms mark_unique
#print axioms plug_noisy
#print axioms plug_left
#print axioms plug_right
#print axioms mask_left
#print axioms mask_right
end MonusDecision.Block
