import Kernel

namespace MonusDecision
open scoped Classical
noncomputable section
universe u

abbrev Color := Fin 13
abbrev Flavor := Fin 2
abbrev Level := Fin 3

structure Node (G : Type u) where
  tag : G
  copy : Fin 4
  col : Color

namespace Block
variable {G : Type u} [Group G]
abbrev K (G : Type u) := Kernel (Node G)
abbrev Shade := Color → Color → Digit

def paint (s : Shade) : K G := ⟨fun x y => s x.col y.col⟩
def Coarse (a : K G) := ∃ s, a = paint s

omit [Group G] in
theorem coarse_paint (s : Shade) : Coarse (paint s : K G) := ⟨s,rfl⟩

omit [Group G] in
theorem coarse_add {a b : K G} (h : Coarse a) (k : Coarse b) : Coarse (a+b) := by
  obtain ⟨s,rfl⟩ := h
  obtain ⟨t,rfl⟩ := k
  exact ⟨fun i j => s i j+t i j,rfl⟩

def mov (g : G) (x : Node G) : Node G := ⟨x.tag*g,x.copy,x.col⟩
def perm (g : G) : K G := ⟨fun x y => if mov g x = y then 1 else 0⟩

@[simp] lemma mov_inv (g : G) (x : Node G) : mov g⁻¹ (mov g x) = x := by
  cases x; simp [mov]
@[simp] lemma inv_mov (g : G) (x : Node G) : mov g (mov g⁻¹ x) = x := by
  cases x; simp [mov]

lemma perm_left (g : G) (a : K G) (x z : Node G) :
    (perm g*a).at' x z = a.at' (mov g x) z := by
  rw [Kernel.product,Digit.solo _ (mov g x)]
  · simp [perm]
  · intro t ht; simp [perm,Ne.symm ht]

lemma perm_right (g : G) (a : K G) (x z : Node G) :
    (a*perm g).at' x z = a.at' x (mov g⁻¹ z) := by
  rw [Kernel.product,Digit.solo _ (mov g⁻¹ z)]
  · simp [perm]
  · intro t ht
    have n : mov g t ≠ z := by intro h; exact ht (by rw [←h,mov_inv])
    simp [perm,n]

theorem perm_mul (g h : G) : perm g * perm h = perm (g*h) := by
  apply Kernel.ext
  intro x z
  rw [perm_left]
  have a : mov h (mov g x)=mov (g*h) x := by simp [mov,mul_assoc]
  change (if mov h (mov g x) = z then 1 else 0 : Digit) = (if mov (g*h) x = z then 1 else 0)
  rw [a]

@[simp] theorem perm_one : perm (1:G) = 1 := by
  apply Kernel.ext
  intro x z
  cases x
  simp [mov,perm]

theorem act_coarse {a : K G} (h : Coarse a) (g : G) : perm g*a=a ∧ a*perm g=a := by
  obtain ⟨s,rfl⟩ := h
  exact ⟨Kernel.ext fun x y => perm_left g (paint s) x y,
         Kernel.ext fun x y => perm_right g (paint s) x y⟩

def U : K G := paint fun _ _ => 1
def all2 : K G := paint fun _ _ => Digit.hi
def H (c : Color) : K G :=
  paint fun i j => if i=c ∧ j=c then 1 else 0

/-- Within-color edges except for the diagonal. No individual thin
color selectors are among the prescribed generating blocks. -/
def hole : K G :=
  ⟨fun x y => if x.col=y.col ∧ x≠y then 1 else 0⟩

def first (n : Color) : Bool :=
  n=1 || n=2 || n=4 || n=5 || n=6 || n=7

def link (r : Flavor) (c d : Color) : Bool :=
  (c != d) && (first (d-c) == (r == 0))

/-- All four ordered sumsets are full. -/
theorem full : ∀ r s : Flavor, ∀ c d : Color,
    ∃ k : Color, link r c k = true ∧ link s k d = true := by
  decide

theorem split_color : ∀ c d : Color, ∃ r : Flavor, link r c d = false := by decide

theorem cover_color : ∀ c d : Color,
    ((if link 0 c d then 1 else 0 : Digit) + (if link 1 c d then 1 else 0 : Digit)) =
      (if c=d then 0 else 1) := by decide

def noise (r : Flavor) : K G :=
  paint fun c d => if link r c d then 1 else 0

def mask (r : Flavor) : K G := 1+noise r
def off : K G := noise 0+noise 1

section
omit [Group G]

theorem e_noise (r : Flavor) : Coarse (noise r : K G) := ⟨_,rfl⟩
theorem e_h (c : Color) : Coarse (H c : K G) := ⟨_,rfl⟩
theorem e_off : Coarse (off : K G) := coarse_add (e_noise 0) (e_noise 1)
theorem e_u : Coarse (U : K G) := ⟨_,rfl⟩

lemma noise_val (r : Flavor) (x y : Node G) :
    (noise r).at' x y = if link r x.col y.col then 1 else 0 := rfl

lemma off_val (x y : Node G) :
    off.at' x y = if x.col=y.col then 0 else 1 :=
  cover_color x.col y.col

theorem hole_cover : (hole : K G)+1+off=U := by
  apply Kernel.ext
  intro x y
  rw [Kernel.add,Kernel.add,Kernel.one,off_val]
  change (if x.col=y.col ∧ x≠y then 1 else 0 : Digit) + _ + _ = 1
  by_cases h : x=y
  · subst y; simp
  · by_cases c : x.col=y.col <;> simp [h,c]

end

theorem hole_commute (g : G) : (hole : K G)*perm g=perm g*hole := by
  apply Kernel.ext
  intro x y
  rw [perm_left,perm_right]
  have e : x ≠ mov g⁻¹ y ↔ mov g x ≠ y := by
    constructor
    · intro n h; exact n (by rw [←h,mov_inv])
    · intro n h; exact n (by rw [h,inv_mov])
  change (if x.col=y.col ∧ x≠mov g⁻¹ y then 1 else 0 : Digit) =
    (if x.col=y.col ∧ mov g x≠y then 1 else 0)
  simp only [e]

theorem mask_commute (g : G) (r : Flavor) : mask r*perm g=perm g*mask r := by
  obtain ⟨a,b⟩ := act_coarse (e_noise r) g
  rw [mask,add_mul,mul_add,one_mul,mul_one,a,b]

omit [Group G] in
theorem many_in (x z : Node G) (c : Color) :
    ∃ i j : Node G, i≠j ∧ i.col=c ∧ j.col=c ∧ x≠i ∧ x≠j ∧ i≠z ∧ j≠z := by
  have aux : ∀ a b : Fin 4, ∃ i j : Fin 4,
      i≠j ∧ a≠i ∧ a≠j ∧ i≠b ∧ j≠b := by decide
  obtain ⟨i,j,h,ai,aj,ib,jb⟩ := aux x.copy z.copy
  exact ⟨⟨x.tag,i,c⟩,⟨x.tag,j,c⟩,fun e => h (congrArg Node.copy e),rfl,rfl,
    fun e => ai (congrArg Node.copy e),fun e => aj (congrArg Node.copy e),
    fun e => ib (congrArg Node.copy e),fun e => jb (congrArg Node.copy e)⟩

end Block
end
#print axioms Block.full
#print axioms Block.hole_cover
#print axioms Block.perm_mul
end MonusDecision
