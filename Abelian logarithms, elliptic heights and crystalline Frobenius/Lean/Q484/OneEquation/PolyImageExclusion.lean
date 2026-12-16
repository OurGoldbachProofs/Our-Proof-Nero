import Q484.OneEquation.SampleImage
import Q484.CompareFull.PolyGrid

namespace Q484.OneEquation
open Q484.CompareFull Q484.Tensor Q484.Scales Q484.Stopping Q484.MovingCompare
open scoped Classical NumberField
open Filter
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 8192

theorem poly_image_exclusion {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {imag : L}
    {M : ℕ → ℕ} {deg : ℕ → ℕ} {k d p e₁ power : ℕ} {E₀ z K₀ C₀ accuracy : ℝ}
    {ηWeight : ℝ} {a c₀ : ℕ} {u T A C : ℝ} {vcount : ℕ} {b₀ cGrid : ℝ} {i₀ : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {mat : Matrix (Fin d) (Fin d) (MvPolynomial ι L)} {D₀ : Matrix (Fin d) (Fin d) ℂ}
    {A₀ : (Fin k → Fin d) → MvPolynomial ι L} {B₀ : ℕ} {t : ℝ}
    {S₀ : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k))}
    (test : GridTest k mat (algebraMap L ℂ) D₀ A₀ (M i₀) (deg i₀) B₀ t S₀)
    (ex : PolyGrid L imag M (fun i => (deg i:ℝ)) k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a c₀ u T A C i₀
      (fun S y => Close S (deg i₀:ℝ) (1/2)
        ((2:ℝ)^(-(((M i₀:ℝ)*(deg i₀:ℝ)^(2*exponent d k))*smoothR (M i₀)^t))) y)) :
    PolyGrid L imag M (fun i => (deg i:ℝ)) k d p e₁ power E₀ z K₀ C₀ ηWeight accuracy vcount b₀ cGrid a c₀ u T A C i₀
      (SampleImage k mat D₀ A₀ (M i₀) B₀ S₀) := by
  unfold PolyGrid
  intro m N β R J₀ J slots P₁ full W₀ nz nb G K _ _ _ _ _ _ _
    σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B b hB hB' hb hb' hU hV hd₀ ha₀ left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz Vars _ _ d₁ hfield hvars fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight poly tensor deg htensor hbudget grid hinj hdegree degree point hZ he tens h₁ left₁ htrue hd₁ ha₁ hsample node
  refine ex σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    hB hB' hb hb' hU hV hd₀ ha₀ left hbad hleft den hne hlog hden hsize Vars d₁ hfield hvars fw
    places hnePlaces hs₁ Kv embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    reps hsep hweight poly tensor deg htensor hbudget grid hinj hdegree degree point hZ he htrue hd₁ ha₁ hsample ?_
  intro v hv i φ hφ
  obtain ⟨g,U',hloc,himage⟩ := node v hv i φ hφ
  exact ⟨g,U',hloc,sampleImage_close test _ _ himage⟩

#print axioms poly_image_exclusion
end Q484.OneEquation
