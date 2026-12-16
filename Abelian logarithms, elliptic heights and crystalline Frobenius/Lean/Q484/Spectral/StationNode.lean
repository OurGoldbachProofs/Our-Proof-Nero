import Q484.Spectral.StationFamily
import Q484.Spectral.ImageComparison
import Q484.Spectral.IncidentSupport
import Q484.Spectral.IncidentDiagonal
import Q484.Spectral.StationDiameter
import Q484.Spectral.NodePlaneFromSystems

namespace Q484.Spectral.StationFamily
open Q484.Upper Real
open scoped Classical
noncomputable section
variable {s d t : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)

/-- The shared-index law of ATG 1.1 on the incident alphabets. -/
def diagonals (d t : ℕ) : Prop :=
  ∀ γ (e : SharedEdge s t), (edgeSupport e).Nonempty →
    0 < Fintype.card (edgeAlphabet d e) →
    let v := (F.chain γ).value (incidentBasis d e) (incidentDiagonal d e)
    0 < v ∧ F.scale * (log v / log 2) =
      F.Δ (chainPosition s U '' edgeSupport e) * (log (Fintype.card (edgeAlphabet d e)) / log 2)

def comparison (d t : ℕ) : Prop :=
  ∀ Y : ChainEntries s d t → ℝ,
    (∀ x, (Y x : ℂ) =
      sharedLabelProduct (fun i => incidentEquiv s d t i (groupLegs s d t x i))) →
    exactComparison Y (planeValue (fun γ => (F.chain γ).value (siteBasis s d t)) F.scale)
      (sSup (Set.range fun ij : ChainSites s × ChainSites s =>
        cartesianLength (chainPosition s U ij.1) (chainPosition s U ij.2))) F.scale

set_option maxHeartbeats 2000000 in
def node [Nonempty Γ] (J : Type) [Fintype J] (L : ℕ) (C H : ℝ)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U) (ht : (t : ℝ) ≤ 2 * U ^ 100)
    (diag : F.diagonals d t) (atg : F.comparison d t) :
    NodePlane J s d t L U C H := by
  let G := imageSystem F.chain d t
  let ω : planeImage F.chain d t := Classical.arbitrary _
  refine nodePlaneFromSystems J L C H G F.scale U F.bounds.1 F.bounds.2
    F.hu F.hsU hd hdU ht ω (bitValue (G ω) d t) (dataValue (G ω) d t)
    F.Δ F.pair F.triple (incidentMult G d t ω) ?_ ?_ ?_
  · intro k i
    have h := diag (planeRepresentative F.chain ω) (k, some i) (edgeSupport_nonempty _)
      (by rw [edgeAlphabet_card_some]; norm_num)
    have hl : log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
    simp only [edgeSupport_image_some, edgeAlphabet_card_some, Nat.cast_ofNat,
      div_self hl, mul_one] at h
    unfold bitValue
    rw [bitTensor_incidentDiagonal]
    exact h
  · intro k
    have h := diag (planeRepresentative F.chain ω) (k, none) (edgeSupport_nonempty _)
      (by rw [edgeAlphabet_card_none]; exact hd)
    simp only [edgeSupport_image_none, edgeAlphabet_card_none] at h
    unfold dataValue
    rw [dataTensor_incidentDiagonal]
    exact h
  · refine imageComparison F.chain _ F.scale ?_ atg
    rw [stationDiameter F.hs F.hu F.hsU]
    exact (planeScaleInterval F.hs F.hu F.hsU F.Δ F.hull F.triple).1

end
end Q484.Spectral.StationFamily
