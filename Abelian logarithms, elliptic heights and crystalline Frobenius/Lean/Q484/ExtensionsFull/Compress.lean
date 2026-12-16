import Q484.ExtensionsFull.Node
import Q484.ExtensionsFull.Global

namespace Q484.ExtensionsFull
open Q484.HeightGrid
open Q484.General
open Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Matrix MvPolynomial
variable {F X Core A Rep W J : Type} [Field F] [NumberField F] [Fintype W] [Fintype X] [DecidableEq X]
  [Fintype Core] [DecidableEq Core] [Fintype A] [DecidableEq A] [Fintype Rep] [DecidableEq Rep]
  {H m N s : ℕ}
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem compress_node (i : Matrix ((Core × A) × Rep) X ℂ)
    (p : Matrix X ((Core × A) × Rep) ℂ) (hp : p * i = 1)
    {L : Type} [Field L] [NumberField L] [Algebra L F] [Algebra L ℂ]
    (φ : F →ₐ[L] ℂ) (σ : F →ₐ[ℚ] ℂ)
    (hs : σ = φ.restrictScalars ℚ ∨ σ = conjEmbedding (φ.restrictScalars ℚ))
    (d size : ℕ) (hsz : 1 ≤ size) (node : W → Fin size) (scale : F)
    (out : Matrix (sliceEndpoint H m N s) X F) (input : Matrix X (sliceEndpoint H m N s) F)
    (op : Fin (m*s) × Bool → J → Matrix X X (MvPolynomial W F))
    (w : Fin (m*s) × Bool → J → F) (c : Fin (m*s) × Bool → Matrix X X F)
    (M : Fin (m*s) × Bool → J → Matrix X X ℂ)
    (block : Fin (m*s) × Bool → J → A → Matrix Core Core ℂ)
    (rankCost fee : Fin (m*s) × Bool → J → ℕ) (err : Fin (m*s) × Bool → J → ℝ) (S : Finset J)
    (h : ∀ t j, j ∈ S → ∃ L E : Matrix X X ℂ,
      ((op t j).map (eval (fun k => gridNode F (node k)))).map φ.toRingHom = M t j + L + E ∧
      L.rank ≤ rankCost t j ∧ ∀ x y, ‖E x y‖ ≤ err t j)
    (hr : ∀ t j, j ∈ S → (i * M t j * p -
      repeatedBlock Rep (Matrix.blockDiagonal (block t j))).rank ≤ fee t j)
    (R δ : ℝ) (hd : 0 ≤ δ)
    (he : ∀ t, (∑ j ∈ S, ‖φ.toRingHom (w t j)‖ * err t j) ≤ δ)
    (B : ℝ) (hB : 0 ≤ B)
    (hdeg : ∀ t i j, (stationPoly op w c S t i j).totalDegree ≤ d)
    (hcoeff : ∀ (ψ : F →ₐ[ℚ] ℂ) t i j, ∀ e ∈ (stationPoly op w c S t i j).support,
      ‖ψ ((stationPoly op w c S t i j).coeff e)‖ ≤ B)
    (hglob : ((d : ℝ) + 1)^Fintype.card W * B * (size : ℝ)^d + δ ≤ R)
    (ho : ∀ x y, ‖(φ.toRingHom scale • out.map φ.toRingHom) x y‖ ≤ R)
    (hi : ∀ x y, ‖input.map φ.toRingHom x y‖ ≤ R)
    (u v coreBound cap entryBound budget : ℝ) (digits width : ℕ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hR : 0 ≤ R) (hc : 0 ≤ coreBound)
    (hpBound : ∀ x y, ‖p x y‖ ≤ u) (hiBound : ∀ x y, ‖i x y‖ ≤ v)
    (cost : Fin (m*s) × Bool → J → ℝ)
    (hblock : ∀ t j, j ∈ S → ∀ b x y, ‖block t j b x y‖ ≤ cost t j)
    (hcore : ∀ t, (∑ j ∈ S, ‖φ.toRingHom (w t j)‖ * cost t j) ≤ coreBound)
    (hwidth : ∀ t, (∑ j ∈ S, fee t j) + (((c t).map φ.toRingHom).rank + ∑ j ∈ S, rankCost t j) ≤ width)
    (hbudget : (Fintype.card X : ℝ)^2 * v * R * u + coreBound ≤ budget)
    (hleft : (Fintype.card X : ℝ) * (v * R) ≤ cap)
    (hright : (Fintype.card X : ℝ) * (R * u) ≤ cap)
    (hcap : coreBound ≤ cap)
    (hentry : cap + 2 / (2 : ℝ)^digits ≤ entryBound) (hdigits : cap ≤ 2^digits)
    (tolerance : ℝ) (htol : (Fintype.card X : ℝ) * R * ((Fintype.card X : ℝ)^(m*s) *
      ((m*s+1 : ℕ) : ℝ) * R^(m*s)) * δ ≤ tolerance) :

    let poly := stationPoly op w c S
    let sample := scale • (sliceMatrix poly word (out.map C) (input.map C)).map
      (eval (fun k => gridNode F (node k)))
    (∀ (ψ : F →ₐ[ℚ] ℂ) (y : W → Fin size) t i j,
      ‖ψ (eval (fun k => gridNode F (y k)) (poly t i j))‖ + δ ≤ R) ∧
    RegisterModel Core Rep H m N s (Fintype.card A) digits width entryBound budget tolerance
      (sample.map σ) := by
  intro poly sample
  have mass := stationMass_le poly d hdeg B hB hcoeff
  have ha := station_global_ha op w c S d size hsz δ R
    ((add_le_add (mul_le_mul_of_nonneg_right mass (by positivity : 0 ≤ (size : ℝ)^d))
      (le_refl δ)).trans hglob) hdeg
  refine ⟨fun ψ y => ha ψ y, ?_⟩
  have model := polynomial_register_model i p hp φ.toRingHom
    (fun k => gridNode F (node k)) scale out input op w c M block rankCost fee err S
    h hr R δ hd he (ha (φ.restrictScalars ℚ) node) ho hi u v coreBound cap
    entryBound budget digits width hu hv hR hc hpBound hiBound cost hblock hcore
    hwidth hbudget hleft hright hcap hentry hdigits tolerance htol
  rcases hs with rfl | rfl
  · exact model
  · exact registerModel_conj model

end Q484.ExtensionsFull
