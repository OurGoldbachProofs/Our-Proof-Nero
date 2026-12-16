import Q484.Spectral.WholePlane
import Q484.Spectral.PlaneScaleBounds

namespace Q484.Spectral
open Real
open scoped Classical
noncomputable section

structure StationFamily (s : ℕ) (U : ℝ) (Γ : Type*) where
  hs : 0 < s
  hu : 40 ≤ U
  hsU : (s : ℝ) ≤ U
  Δ : Set (ℝ × ℝ) → ℝ
  hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B
  pair : ∀ p q, Δ {p,q} = (cartesianLength p q + cartesianLength q p) / 2
  triple : ∀ p q r, Δ {p,q,r} =
    (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2
  system : Γ → WholePlane Δ

namespace StationFamily
variable {s : ℕ} {U : ℝ} {Γ : Type*} (F : StationFamily s U Γ)

def scale : ℝ := F.Δ (Set.range (chainPosition s U))

theorem bounds : 0 < F.scale ∧ F.scale ≤ 2 :=
  planeScaleBounds F.hs F.hu F.hsU F.Δ F.hull F.triple

theorem extended_pos : 0 < F.Δ (Set.range (extendedPosition s U)) := by
  rw [projectedScale F.hs F.hu F.hsU F.hull]
  exact F.bounds.1

def chain (γ : Γ) : OrdinarySystem (ChainSites s) :=
  (F.system γ).atSites _ (chainPosition s U)
    (chainPosition_injective F.hs F.hu F.hsU) F.bounds.1

def projected (γ : Γ) : OrdinarySystem (ExtendedSites s) :=
  (F.system γ).atSites _ (extendedPosition s U)
    (extendedPosition_injective F.hs F.hu F.hsU) F.extended_pos

def lifted {d t : ℕ} (ω : planeImage F.chain d t) :=
  F.projected (planeRepresentative F.chain ω)

theorem extend {d t : ℕ} (ω : planeImage F.chain d t) (V : SiteTensor s d t) :
    (F.lifted ω).value (extendedBasis s d t) (extendTensor V) =
      (imageSystem F.chain d t ω).value (siteBasis s d t) V :=
  (F.system (planeRepresentative F.chain ω)).station
    F.hs F.hu F.hsU F.hull F.bounds.1 F.extended_pos V

end StationFamily
end
end Q484.Spectral
