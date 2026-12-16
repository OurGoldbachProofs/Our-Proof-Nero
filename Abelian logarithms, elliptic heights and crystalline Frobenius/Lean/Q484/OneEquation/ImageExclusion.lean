import Q484.OneEquation.SampleImage
import Q484.CompareFull.ExpandedGrid

namespace Q484.OneEquation
open Q484.CompareFull Q484.Tensor Q484.Scales Q484.Stopping Q484.MovingCompare
open scoped Classical NumberField
open Filter
set_option maxHeartbeats 3200000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 8192

theorem image_exclusion {L : Type} [Field L] [NumberField L] [Algebra L ℂ] {imag : L}
    {M : ℕ → ℕ} {deg : ℕ → ℕ} {k d p e₁ power : ℕ} {E₀ z K₀ C₀ accuracy : ℝ}
    {vcount : ℕ} {b₀ cGrid : ℝ} {i₀ : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {mat : Matrix (Fin d) (Fin d) (MvPolynomial ι L)} {D₀ : Matrix (Fin d) (Fin d) ℂ}
    {A₀ : (Fin k → Fin d) → MvPolynomial ι L} {B₀ : ℕ} {t : ℝ}
    {S₀ : AddSubgroup ((Fin k → Fin d) → ZMod (M i₀ ^ k))}
    (test : GridTest k mat (algebraMap L ℂ) D₀ A₀ (M i₀) (deg i₀) B₀ t S₀)
    (ex : ExpandedGrid L imag M (fun i => (deg i:ℝ)) k d p e₁ power E₀ z K₀ C₀ accuracy vcount b₀ cGrid i₀
      (fun S y => Close S (deg i₀:ℝ) (1/2)
        ((2:ℝ)^(-(((M i₀:ℝ)*(deg i₀:ℝ)^(2*exponent d k))*smoothR (M i₀)^t))) y)) :
    ExpandedGrid L imag M (fun i => (deg i:ℝ)) k d p e₁ power E₀ z K₀ C₀ accuracy vcount b₀ cGrid i₀
      (SampleImage k mat D₀ A₀ (M i₀) B₀ S₀) := by
  unfold ExpandedGrid
  intro m N s H n J nz σ Λ F K I κ _ _ _ _ W _ _ _ _ _ _ _ _ _ _
    full idx e key v H₀ rest b f A D₁ hda hA U V huv hvu _ _ σ₀ r B δ hB hδ
    Ξ Z encode Wexp budget ha hd hW hH hn hdim hwidth den hne size hs hden hall hsize hlog hε
    e₀ C R q P heq hm hi hr hP hsplit hWexp hbud scale radius sz Vars _ _ d₁ hfield hcard fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    Ω single expand hexpand den₀ hne₀ hdenCost hzden hzall replacement grid hinj hdegree degree point hZ he sampleSize S tensor node
  refine ex W full idx e key v H₀ rest b f A D₁ hda hA U V huv hvu σ₀ r B δ hB hδ
    Z encode ha hd hW hH hn hdim hwidth den hne hs hden hall hsize hlog hε
    heq hm hi hr hP hsplit hWexp hbud Vars d₁ hfield hcard fw places hnePlaces
    hs₁ Kv embed hdense prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    single expand hexpand den₀ hne₀ hdenCost hzden hzall replacement grid hinj hdegree degree point
    hZ he sampleSize S tensor ?_
  intro place hplace i φ
  obtain ⟨g,U',hloc,himage⟩ := node place hplace i φ
  exact ⟨g,U',hloc,sampleImage_close test _ _ himage⟩

#print axioms image_exclusion
end Q484.OneEquation
