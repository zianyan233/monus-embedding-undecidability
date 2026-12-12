import Patterns

/-! The only exceptional block operators are the within-color hole
and the two noisy masks. A third exceptional operator always erases
the group coordinate, regardless of intervening group shifts. -/
namespace MonusDecision.Block
open scoped Classical
noncomputable section
universe u
variable {G : Type u}

abbrev Event := Option Flavor

def special : Event → K G
  | none => hole
  | some r => mask r

def run (w : List Event) : K G := (w.map special).prod

@[simp] lemma run_nil : (run [] : K G)=1 := rfl
@[simp] lemma run_cons (c : Event) (w : List Event) : (run (c::w) : K G)=special c*run w := rfl

lemma run_app (u v : List Event) : (run (u++v) : K G) = run u*run v := by
  simp only [run,List.map_append,List.prod_append]

lemma pass {a : K G} (h : Coarse a) (c : Event) :
    Coarse (special c*a) ∧ Coarse (a*special c) := by
  cases c with
  | none => exact ⟨(hole_coarse h).1,(hole_coarse h).2.1⟩
  | some r =>
    simp only [special,mask,add_mul,mul_add,one_mul,mul_one]
    exact ⟨coarse_add h (coarse_times (e_noise r) h),coarse_add h (coarse_times h (e_noise r))⟩

lemma carry {a : K G} (h : Coarse a) (w : List Event) :
    Coarse (run w*a) ∧ Coarse (a*run w) := by
  induction w generalizing a with
  | nil => simpa using h
  | cons c w ih =>
    rw [run_cons,mul_assoc,←mul_assoc a]
    exact ⟨(pass (ih h).1 c).1,(ih (pass h c).2).2⟩

lemma triple (a b c : Event) :
    Coarse ((special a : K G)*special b*special c) := by
  cases a with
  | none =>
    cases b with
    | none => exact (pass coarse_holes c).2
    | some r =>
      cases c with
      | none =>
        rw [show (special none : K G)*special (some r)=special (some r)*special none
          from (mask_hole r).symm,mul_assoc]
        exact (pass coarse_holes (some r)).1
      | some s =>
        rw [mul_assoc]
        exact (pass (coarse_masks r s) none).1
  | some r =>
    cases b with
    | some s => exact (pass (coarse_masks r s) c).2
    | none =>
      cases c with
      | none =>
        rw [mul_assoc]
        exact (pass coarse_holes (some r)).1
      | some s =>
        rw [show (special (some r) : K G)*special none=special none*special (some r)
          from mask_hole r,mul_assoc]
        exact (pass (coarse_masks r s) none).1

theorem coarse_long (w : List Event) (h : 2 < w.length) :
    Coarse (run w : K G) := by
  match w with
  | [] | [_] | [_,_] => simp at h
  | a::b::c::w =>
    rw [run_cons,run_cons,run_cons,←mul_assoc,←mul_assoc]
    exact (carry (triple a b c) w).2

variable [Group G]

lemma run_move (w : List Event) (g : G) : run w*perm g = perm g*run w := by
  induction w with
  | nil => simp
  | cons c w ih =>
    have sp : special c*perm g = perm g*special c := by
      cases c with
      | none => exact hole_commute g
      | some r => exact mask_commute g r
    rw [run_cons,mul_assoc,ih,←mul_assoc,sp,mul_assoc]

def token (g : G) (w : List Event) : K G := perm g*run w

theorem token_mul (g h : G) (u v : List Event) :
    token g u * token h v = token (g*h) (u++v) := by
  unfold token
  rw [←mul_assoc, mul_assoc (perm g),run_move,←mul_assoc,perm_mul,run_app,mul_assoc]

theorem token_long (g : G) (w : List Event) (h : 2 < w.length) :
    Coarse (token g w) := by
  have k := coarse_long (G:=G) w h
  rw [token,(act_coarse k g).1]
  exact k

theorem coarse_token {a : K G} (h : Coarse a) (g : G) (w : List Event) :
    Coarse (token g w * a) ∧ Coarse (a * token g w) := by
  obtain ⟨p,q⟩ := carry h w
  rw [token,mul_assoc,←mul_assoc a,(act_coarse p g).1,(act_coarse h g).2]
  exact ⟨p,q⟩

end
#print axioms coarse_long
#print axioms token_mul
#print axioms token_long
end MonusDecision.Block
