import Q473Plus.Volume.Cartier

namespace Q473Plus.Volume.Cartier

variable {A I : Type} [AddCommGroup A] [Module ℂ A]
    {R : I → Type} [∀ i, CommRing (R i)] [∀ i, Algebra ℂ (R i)]
    [∀ i, IsDomain (R i)] (chart : ∀ i, A →ₗ[ℂ] R i)
    (x : ∀ i, R i) (hx : ∀ i, x i ≠ 0)

def globalVanishing (j : ℕ) : Submodule ℂ A :=
  ⨅ i, vanishing (chart i) (x i) j

omit [∀ i, IsDomain (R i)] in
theorem globalZero : globalVanishing chart x 0 = ⊤ := by
  simp [globalVanishing, zero_stage]

abbrev Fibre (i : I) := R i ⧸ Ideal.span ({x i} : Set (R i))

noncomputable def localRestriction (j : ℕ) (i : I) :
    globalVanishing chart x j →ₗ[ℂ] Fibre x i :=
  (restrict (chart i) (x i) (hx i) j).comp
    (Submodule.inclusion (iInf_le (fun k => vanishing (chart k) (x k) j) i))

/-- Multiple local trivializations retain all nilpotents of the
scheme-theoretic divisor. The coefficients b represent the auxiliary
section after restriction. -/
noncomputable def restrictionTuple (j : ℕ) (b : ∀ i, Fibre x i) :
    globalVanishing chart x j →ₗ[ℂ] (∀ i, Fibre x i) :=
  LinearMap.pi fun i => (LinearMap.mul ℂ (Fibre x i) (b i)).comp
    (localRestriction chart x hx j i)

theorem tuple_zero_iff (j : ℕ) (b : ∀ i, Fibre x i)
    (hb : ∀ i, Function.Injective (fun z : Fibre x i => b i * z))
    (s : globalVanishing chart x j) :
    restrictionTuple chart x hx j b s = 0 ↔
      s.val ∈ globalVanishing chart x (j+1) := by
  constructor
  · intro h
    apply (Submodule.mem_iInf (fun i => vanishing (chart i) (x i) (j+1))).mpr
    intro i
    let si := Submodule.inclusion (iInf_le (fun k => vanishing (chart k) (x k) j) i) s
    apply (restrict_zero_iff (chart i) (x i) (hx i) j si).mp
    apply hb i
    change b i * restrict (chart i) (x i) (hx i) j si = b i * 0
    rw [mul_zero]
    exact congrFun h i
  · intro h
    funext i
    let si := Submodule.inclusion (iInf_le (fun k => vanishing (chart k) (x k) j) i) s
    change b i * restrict (chart i) (x i) (hx i) j si = 0
    have hi := (Submodule.mem_iInf (fun i => vanishing (chart i) (x i) (j+1))).mp h i
    rw [(restrict_zero_iff (chart i) (x i) (hx i) j si).mpr hi, mul_zero]

end Q473Plus.Volume.Cartier
