import Q484.Arch.TraceSpecialization

namespace Q484.Projection
open MvPolynomial Q484.Arch

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

private theorem injective_away {B L : Type*} [CommRing B] [Field L]
    [Algebra B L] [IsFractionRing B L] (d : B) (hd : IsUnit (algebraMap B L d)) :
    Function.Injective (IsLocalization.Away.lift d hd : Localization.Away d →+* L) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers d)]
  intro x y
  constructor
  · exact fun h => congrArg _ h
  · intro h
    rw [IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq] at h
    exact congrArg _ (IsFractionRing.injective B L h)

variable {ι σ B K L : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing B] [IsDomain B] [Algebra ℂ B] [Algebra (MvPolynomial σ ℂ) B]
    [IsScalarTower ℂ (MvPolynomial σ ℂ) B]
    [Field K] [Field L] [Algebra K L] [Module.Finite K L] [Algebra.IsSeparable K L]
    [Algebra (MvPolynomial σ ℂ) K] [Algebra B L] [IsFractionRing B L]
    [Algebra (MvPolynomial σ ℂ) L] [IsScalarTower (MvPolynomial σ ℂ) B L]
    [IsScalarTower (MvPolynomial σ ℂ) K L]

theorem localized_trace_eval (b : Module.Basis ι K L) (basis : ι → B)
    (hb : ∀ i, algebraMap B L (basis i) = b i) (s : B)
    (A : Matrix ι ι (MvPolynomial σ ℂ)) (v : ι → MvPolynomial σ ℂ)
    (hA : (algebraMap (MvPolynomial σ ℂ) K).mapMatrix A = Algebra.traceMatrix K b)
    (hv : ∀ i, algebraMap (MvPolynomial σ ℂ) K (v i) =
      Algebra.trace K L (b i * algebraMap B L s))
    (ev : B →ₐ[ℂ] ℂ) (hne : ev (algebraMap (MvPolynomial σ ℂ) B A.det) ≠ 0) :
    eval (Sum.elim (fun i => ev (algebraMap (MvPolynomial σ ℂ) B (X i)))
      (Sum.elim (fun i => ev (basis i))
        (fun _ => (ev (algebraMap (MvPolynomial σ ℂ) B A.det))⁻¹))) (traceChart A v) = ev s := by
  let d := algebraMap (MvPolynomial σ ℂ) B A.det
  let S := Localization.Away d
  have hd : d ≠ 0 := fun h => hne ((congrArg ev h).trans (map_zero ev))
  have hL : IsUnit (algebraMap B L d) := isUnit_iff_ne_zero.mpr
    (fun h => hd (IsFractionRing.injective B L (h.trans (map_zero _).symm)))
  have he : IsUnit (ev.toRingHom d) := isUnit_iff_ne_zero.mpr hne
  let j : S →+* L := IsLocalization.Away.lift d hL
  let e : S →+* ℂ := IsLocalization.Away.lift d he
  let g := (algebraMap B S).comp (algebraMap (MvPolynomial σ ℂ) B)
  let δ : S := IsLocalization.Away.invSelf d
  have hj (a : B) : j (algebraMap B S a) = algebraMap B L a :=
    IsLocalization.Away.lift_eq d hL a
  have hev (a : B) : e (algebraMap B S a) = ev a := IsLocalization.Away.lift_eq d he a
  have hg (p : MvPolynomial σ ℂ) :
      j (g p) = algebraMap K L (algebraMap (MvPolynomial σ ℂ) K p) := by
    rw [RingHom.comp_apply, hj, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  have hδ : δ * g A.det = 1 := by
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf d
  have hδe : e δ = (ev d)⁻¹ := by
    apply mul_right_cancel₀ hne
    change e δ * ev d = (ev d)⁻¹ * ev d
    rw [inv_mul_cancel₀ hne, ← hev, ← map_mul]
    exact (congrArg e hδ).trans (map_one e)
  let t := fun i => ev (algebraMap (MvPolynomial σ ℂ) B (X i))
  have ht (p : MvPolynomial σ ℂ) : e (g p) = eval t p := by
    rw [RingHom.comp_apply, hev]
    exact AlgHom.congr_fun (aeval_unique (ev.comp (IsScalarTower.toAlgHom ℂ
      (MvPolynomial σ ℂ) B))) p
  have H := trace_specialization b (algebraMap B L s) (algebraMap (MvPolynomial σ ℂ) K)
    A v hA hv g j (injective_away d hL) hg (fun i => algebraMap B S (basis i))
    (algebraMap B S s) δ (fun i => (hj _).trans (hb i)) (hj s) hδ e t ht
  simpa only [hev, hδe] using H

end Q484.Projection
