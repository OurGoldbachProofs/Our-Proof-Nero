import Q484.QuantFull.SelectedPoly
import Q484.QuantFull.MovingReceiveProof
import Q484.QuantFull.GraphReceiveProof
import Q484.QuantFull.MovingInverse
import Q484.QuantFull.MovingFieldBound
import Q484.OneEquation.OrdinaryTargets
namespace Q484.QuantTheta
open Q484.CompareFull Q484.OnePlaceFull
open Q484.Main Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384


variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u₁ : ℕ} {E₁ : ℝ} {l₀ : ι → K}


open scoped Matrix
open Q484.Stopping Q484.OneEquation Q484.Division NumberField

theorem selectedReceiveComparison {seq : QuantitativeInput r u₁ E₁ l₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A C₁ : ℝ} {b₁ : ℕ} (hA : 1 ≤ A) (hb : 1 ≤ b₁) (hC : ScaleBound b₁ u₁ C₁)
    (hsize : 4*(u₁:ℝ) ≤ A*(Real.log 2/40))
    {stage M q : ℕ → ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ}
    (hτ : τ ≠ 0) (hu : U.det ≠ 0)
    (stop : Stopped seq A C₁ τ U v p stage q M)
    (B : Type) [Field B] [NumberField B] [Algebra B ℂ] (imag : B) (himag : imag^2 = -1)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    (e : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (flux : fixedTerminalFlux ordinaryTargets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (u T C : ℝ) (hT : 49 ≤ T) (hu₀ : 45 ≤ u) (huz : u+3 ≤ z)
    (ιe : Fin d ≃ Letter ι)
    (v₀ : Ideal (𝓞 B)) [v₀.IsMaximal] [v₀.LiesOver (Ideal.span {(p : ℤ)})]
    (W : Finset ℕ) (L' : ℕ → Type) [∀ n, Field (L' n)] [∀ n, NumberField (L' n)]
    [∀ n, Algebra B (L' n)] [∀ n, FiniteDimensional B (L' n)]
    (point : ∀ n v, ι → receiveField (L' n) p v₀ v)
    (lift : ∀ n v, receiveField (L' n) p v₀ v →+* K)
    (isom : ∀ n v x, ‖lift n v x‖ = ‖x‖) (hp : ∀ n v i, lift n v (point n v i) = l₀ i)
    (g : ∀ n, (L' n ≃ₐ[B] L' n) → (Matrix (Fin d) (Fin d) (ZMod (M n^(Fintype.card ι * r))))ˣ)
    (hdisc : ∀ᶠ n in atTop, (Module.finrank ℚ (L' n):ℝ) + Q484.Division.rootDiscr (L' n) ≤
      divisionBoundConstant B W * ((M n ^ (Fintype.card ι * r) : ℕ):ℝ)^(e+1))
    (ball : ∀ (F : Type) [Field F] [NumberField F], Q484.Local.complexBallApproximation F) :
    let k := Fintype.card ι * r
    let F := fun n => powerForms k τ U v C₁ (seq.powerStage A n (u₁-1)) (seq.powerStage A n) (stage n)
    ∃ j w : ℕ, j < u₁ ∧ w ≤ u₁-j ∧
    (∃ᶠ n in atTop, stage n = j ∧ Module.finrank ℂ (equationSpace ℂ (F n)) = w) ∧
    ∃ β L : ℝ, 0 < β ∧ β < 1 ∧ 0 < L ∧ L*β < exponent d k ∧
    let D := fun n => ⌈stageD β L (seq.powerStage A n (stage n))⌉₊
    PaperScale M D ∧
    (∀ b : ℝ, 0 < b → ∀ᶠ n in atTop,
      ‖MvPolynomial.aeval l₀ (MvPolynomial.map (algebraMap ℤ ℚ) (seq.f n))‖ ≤
        (2:ℝ)^(-40*((M n:ℝ)*(D n:ℝ)^b))) ∧
    ∃ accuracy : ℝ, 0 < accuracy ∧
    ∀ (power : ℕ) (E₀ c K₀ C₀ : ℝ),
    2*(2*(z+1)+1) ≤ E₀ → ((2*(k+65):ℕ):ℝ) ≤ c → 10*c ≤ z → 0 ≤ C₀ →
    ∀ (bound : ℕ) (b cGrid : ℝ), 43 ≤ b → b+5 ≤ z → b+2 ≤ cGrid →
    ∀ᶠ n in atTop, stage n = j →
      (∀ w : ι → ℂ, ∀ l ∈ equationSpace ℂ (F n), tensorShear k w l ∈ equationSpace ℂ (F n)) →
      GraphBudget seq τ U v A C₁ j n (M n) ιe (g n) →
      GraphReceive seq B M D d p power ιe E₀ z K₀ C₀ accuracy bound b cGrid u T C n
        (L' n) v₀ (point n) τ U v (g n) := by
  intro k F
  obtain ⟨j,w,hj,hw,freq,β,L,hβ,hβ',hl,hg,scale,small,accuracy,hpos,run⟩ :=
    selectedPolyComparison hs hr hA hb hC hsize hτ hu stop B imag himag hk hdim
      (k*(e+1)+1) z hz ordinaryTargets (ordinary_data seed) (fun _ h => h.2) flux seed
      k u T 1 C hT hu₀ huz ιe
  let D := fun n => ⌈stageD β L (seq.powerStage A n (stage n))⌉₊
  refine ⟨j,w,hj,hw,freq,β,L,hβ,hβ',hl,hg,scale,small,accuracy,hpos,?_⟩
  intro power E₀ c K₀ C₀ hE₀ hc hzc hC₀ bound b cGrid hb₀ hzb hbc
  obtain ⟨V,B₀,hinv,hB,hU,hV⟩ := movingInverse ιe hτ hu v
  filter_upwards [run power E₀ c K₀ C₀ hE₀ hc hzc hC₀ bound b cGrid hbc,
    movingReceive_of_poly seq scale hk hdim B ιe bound hb₀ hzb (p:=p) v₀,
    movingFieldBound B W k e scale.m_top, hdisc, scale.m_top.eventually (eventually_gt_atTop 0),
    (tendsto_natCast_atTop_atTop.comp scale.m_top).eventually (eventually_ge_atTop B₀)]
    with n poly move field disc hM hB'
  intro hn stable budget
  have hm : MovingReceive seq B M D d p (k*(e+1)+1) power ιe E₀ z K₀ C₀ accuracy bound b cGrid k u T 1 C n (L' n) v₀ (point n)
      (integerTest seq B ιe τ U v A C₁ j n (M n) bound) := move (e₁:=k*(e+1)+1) (power:=power) (E₀:=E₀) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (cGrid:=cGrid) (a:=k) (u:=u) (T:=T) (A:=1) (C:=C)
    (test:=integerTest seq B ιe τ U v A C₁ j n (M n) bound)
    (L' n) (point n) (lift n) (isom n) (hp n) (field _ disc) (ball _) (poly hn stable)
  unfold GraphReceive
  intro k₁ m₁ N₁ β₁ R₁ J₁ slots₁ U₁ nz nb G grp fin dec σ₀
  exact graphReceive_of_moving seq B (power:=power) (E₀:=E₀) (z:=z) (K₀:=K₀) (C₀:=C₀)
    (accuracy:=accuracy) (bound:=bound) (b₀:=b) (cGrid:=cGrid) (u:=u) (T:=T) (C:=C) (M:=M) (D:=D) (i₀:=n) (e₁:=k*(e+1)+1) ιe (L' n) v₀ (point n) τ U v A C₁ j (g n)
    budget V hB hB' hinv hU hV hm σ₀

#print axioms selectedReceiveComparison
end Q484.QuantTheta

