import Q473Plus.Exact.RealizationSymplectic

namespace Q473Plus.Surface
open Q473Plus.Exact.Words
open scoped commutatorElement

abbrev Plane (R : Type*) := Fin 2 → R
abbrev Space (R : Type*) := Plane R × Plane R

variable {R : Type*} [CommRing R]

/-- aI + bA, where A is symmetric with A² = A + I. -/
def block (a b : R) (v : Plane R) : Plane R :=
  fun i => if i = 0 then (a+b)*v 0 + b*v 1 else b*v 0 + a*v 1

def upper (a b : R) (v : Space R) : Space R := (v.1 + block a b v.2, v.2)
def lower (a b : R) (v : Space R) : Space R := (v.1, v.2 + block a b v.1)
def torus (v : Space R) : Space R := (block 0 1 v.1, block (-1) 1 v.2)

private theorem torus_word (v : Space R) :
    upper 0 1 (lower 1 (-1) (upper 0 1
      (upper (-1) 0 (lower 1 0 (upper (-1) 0 v))))) = torus v := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [upper,lower,block,torus] <;> ring

private theorem upper_word (a b : R) (v : Space R) :
    torus (upper (b-a) a v) = upper a b (upper (b-a) a (torus v)) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [upper,block,torus] <;> ring

private theorem lower_word (a b : R) (v : Space R) :
    torus (lower (-b) (-a-b) v) = lower a b (lower (-b) (-a-b) (torus v)) := by
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [lower,block,torus] <;> ring

variable {G : Type*} [Group G] [MulAction G (Space R)]

def containsBlocks (H : Subgroup G) (R : Type*) [CommRing R] [MulAction G (Space R)] : Prop :=
  (∀ a b : R, ∃ g ∈ H, ∀ v : Space R, g • v = upper a b v) ∧
  (∀ a b : R, ∃ g ∈ H, ∀ v : Space R, g • v = lower a b v)

theorem containsBlocks.step {H J : Subgroup G} (h : containsBlocks H R)
    (comm : ∀ x ∈ H, ∀ y ∈ H, ⁅x,y⁆ ∈ J) : containsBlocks J R := by
  obtain ⟨u,hu,eu⟩ := h.1 0 1
  obtain ⟨l,hl,el⟩ := h.2 1 (-1)
  obtain ⟨w,hw,ew⟩ := h.1 (-1) 0
  obtain ⟨m,hm,em⟩ := h.2 1 0
  let d := u*(l*(u*(w*(m*w))))
  have hd : d ∈ H := H.mul_mem hu (H.mul_mem hl (H.mul_mem hu
    (H.mul_mem hw (H.mul_mem hm hw))))
  have ed (v : Space R) : d • v = torus v := by
    simp only [d,mul_smul,eu,el,ew,em,torus_word]
  constructor
  · intro a b
    obtain ⟨y,hy,ey⟩ := h.1 (b-a) a
    refine ⟨⁅d,y⁆,comm d hd y hy,?_⟩
    have e (z : Space R) : d • (y • z) = upper a b (y • (d • z)) := by
      simp only [ed,ey,upper_word]
    intro v
    rw [commutatorElement_def,mul_smul,mul_smul,mul_smul,e,smul_inv_smul,smul_inv_smul]
  · intro a b
    obtain ⟨y,hy,ey⟩ := h.2 (-b) (-a-b)
    refine ⟨⁅d,y⁆,comm d hd y hy,?_⟩
    have e (z : Space R) : d • (y • z) = lower a b (y • (d • z)) := by
      simp only [ed,ey,lower_word]
    intro v
    rw [commutatorElement_def,mul_smul,mul_smul,mul_smul,e,smul_inv_smul,smul_inv_smul]

theorem containsBlocks.fixedZero (h : containsBlocks (⊤ : Subgroup G) R)
    (n : ℕ) (v : Space R) (fixed : ∀ g ∈ Subgroup.derivedSeries G n, g • v = v) :
    v = 0 := by
  have all : containsBlocks (Subgroup.derivedSeries G n) R := by
    clear fixed
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [Subgroup.derivedSeries_succ]
      exact ih.step fun _ hx _ hy => Subgroup.commutator_mem_commutator hx hy
  obtain ⟨u,hu,eu⟩ := all.1 1 0
  obtain ⟨l,hl,el⟩ := all.2 1 0
  have e := congrArg Prod.fst ((eu v).symm.trans (fixed u hu))
  have f := congrArg Prod.snd ((el v).symm.trans (fixed l hl))
  apply Prod.ext <;> funext i <;> fin_cases i
  · simpa [lower,block] using congrFun f 0
  · simpa [lower,block] using congrFun f 1
  · simpa [upper,block] using congrFun e 0
  · simpa [upper,block] using congrFun e 1

end Q473Plus.Surface

