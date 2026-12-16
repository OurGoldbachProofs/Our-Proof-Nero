import Q484.JointCrystal.CurveBoxMarkedH
import Q484.JointCrystal.CurveBoxMarkedSeparation
import Q484.JointCrystal.CurveBoxShiftData
import Q484.JointCrystal.CurveBoxShiftContinuation
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxShiftEvaluate
import Q484.JointCrystal.CurveBoxShortGerm
import Q484.JointCrystal.CurveBoxMarkedGerm

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 2500000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₂ h₃ ht hX hY in
theorem markedSection {A L E : Type} [AddCommGroup A] [AddCommGroup L] [AddCommGroup E]
    (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (T : A →+ W.Point) (l : L →+ W.Point) (hi : Function.Injective T)
    (tors : ∀ a, ∃ n : ℕ, 0 < n ∧ n • a = (0 : A))
    (hl : ∀ z (n : ℕ), 0 < n → n • l z = 0 → l z = 0)
    (M : CurveBoxShiftData D A L)
    (hx : ∀ a z, M.x a z = affineCoords W (T a + l z) false)
    (hy : ∀ a z, M.y a z = 2*affineCoords W (T a + l z) true)
    {u : K} (hu : D.B*‖u‖ < 1) (hu₀ : u ≠ 0)
    (hQ : d.germPoint u ≠ 0)
    (hqx : affineCoords W (d.germPoint u) false = hValue d.t u / hValue d.w u)
    (hqy : affineCoords W (d.germPoint u) true = -1 / hValue d.w u)
    {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖)
    (hsmall : (D.B/r/r)*‖u‖ < 1)
    (a : A) (ha : a ≠ 0) (z q : L) (hq : l q = d.germPoint u)
    (hn : l z ≠ 0) (uq : l z ≠ -l q)
    (b : K) (hb : M.b a z = M.b a 0+b-curveBoxSlope W (T a) (l z))
    (s : A →+ E) (e : L →+ E) (c : E → K) (f : W.Point → K)
    (frame : CurveBoxRegularFrame (l z) (d.germPoint u) (hValue d.t u) d.germPoint f)
    (law : c (s a + e z) = c (s a) * c (e z) * f (T a))
    (read : ∀ w, c (s a + e w) = hValue (D.shiftH (M.x a w) (M.y a w) (M.b a w)) u) :
    SeriesValue u (D.shiftH (affineCoords W (l z) false) (2*affineCoords W (l z) true) b)
      (c (e z)) := by
  obtain ⟨hp,pu,pq,sep,sum,ne,op⟩ := curveBoxMarkedSeparation W T l hi tors hl ha z q hn
    (hq.trans_ne hQ) uq
  rw [hq] at pq sep sum uq
  have bound := M.bound a ha z
  have base := M.bound a ha 0
  rw [hx,hy] at bound
  rw [hx,hy,map_zero,add_zero] at base
  apply D.markedH p d h₁ h₂ h₃ ht hX hY hu hu₀ hQ hqx hqy _ _ hp hn pu pq uq sep sum
    hg₂ hg₃ ne op _ _ _ hb bound base hr hr₁ hfac hsmall f frame
  have zero := read 0
  rw [hx,hy,map_zero,add_zero,map_zero,add_zero] at zero
  rw [read,zero,hx,hy] at law
  exact law

end Q484.JointCrystal.CurveBoxShort
