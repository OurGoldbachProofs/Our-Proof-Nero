import Q484.MovingCompare.AssignedMono
import Q484.MovingCompare.EdgeBudget
import Q484.MovingCompare.PackBudget
import Q484.Spectral.StationBudget
namespace Q484.MovingCompare
open Q484.Spectral Q484.Upper Q484.Criterion Real
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

structure Packing (s d u A I H ρ : ℕ) : Prop where
  ha : 0 < A
  hi : 0 < I
  hh : 0 < H
  hs : s+1 ≤ u
  hc : A * I ≤ 2^u
  vol : (A : ℝ)*I*H ≤ 2^s*d*(1+1/(u : ℝ)^200)
  gain : 7 * log 2 + 600 * log u ≤ (s : ℝ)*log 2 - log A - 2*log H
  rank : (ρ : ℝ) ≤ (A : ℝ)*I*H*((u : ℝ)^500)⁻¹

theorem Packing.assigned {s d u A ρ t : ℕ} {Γ : Type}
    {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (p : Packing s d u A (Fintype.card I) (Fintype.card H) ρ)
    (F : StationFamily s u Γ) (hd : 0 < d)
    (lower : ∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v})
    (tree : ∀ p q r v, F.Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (extn : F.localExtension) (wires : F.wireValues) (ω : planeImage F.chain d t) :
    Nonempty (AssignedSystem ((imageSystem F.chain d t ω).value (siteBasis s d t))
      F.scale (edgeExpense s (stationAbscissa s u) u
        ((s : ℝ)+log d/log 2+((u : ℝ)^100)⁻¹-((s : ℝ)-1)/2) (((s : ℝ)-1)/2)) I H A ρ) := by
  have hu : 8 ≤ (u : ℝ) := le_trans (by norm_num) F.hu
  have hu' : 2 ≤ u := by exact_mod_cast (show 2 ≤ (u : ℝ) by linarith)
  obtain ⟨c,h,r,hr,hc,hi,hh,hρ,hdim,hgap⟩ :=
    pack_budget p.ha p.hi p.hh hd hu' p.hs p.hc p.vol p.gain p.rank
  let phys := F.physicalBudget (A := A) (I := I) (H := H) (ρ := ρ) ω c h hr
    lower tree extn wires hc
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using hi)
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using hh)
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using hρ)
  exact ⟨assigned_mono (StationFamily.assigned phys) F.bounds.1
    (fun i _ => edge_budget F.hs hu F.hsU hd hdim hgap i)⟩

end Q484.MovingCompare
