import Q473Plus.Cad.CommonStage
import Q473Plus.Volume.LoopBoundary
open NormedSpace Set Filter LieAlgebra Topology Module
namespace Q473Plus.Volume
open Q473Plus.Cad
inductive StageGeometry {p : ℕ} [Fact p.Prime] {G A L : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedRing A] [NormedAlgebra ℚ_[p] A] [Algebra ℚ A]
    [IsScalarTower ℚ ℚ_[p] A] [LieRing L] [LieAlgebra ℚ L]
    (T : ℕ → Subgroup G) (b : ℕ) (ρ : G →* Aˣ) (D : LieIdeal ℚ L)
    (f : L →ₗ[ℚ] A) (canonical : ℕ → ℝ) : Prop where
  | ofFiber {ι B : Type} [Fintype ι] [Group B] {r : ℕ}
    {S : ℕ → Type} [∀ n, Fintype (S n)]
    (z : ι → B) (σ : ι → ∀ j, Equiv.Perm (S j)) (γ : ι → T b) (act : ι → L ≃ₗ⁅ℚ⁆ L)
    (identify : ∀ j, S j ≃ T b ⧸ (T (b+j)).comap (T b).subtype)
    (w : B →* Equiv.Perm (retainedSum D))
    (ha : ∀ i x, f (act i x) = adjointMatrix ρ (γ i).val (f x))
    (equiv : ∀ i j y, identify j (σ i j y) = γ i • identify j y)
    (inj : Function.Injective w) (compat : ∀ i x, (w (z i) x).val = act i x.val)
    {m : ℕ → ℕ} (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (hmpos : ∀ k, 0 < m k)
    (data : ℕ → ∀ k, Restrictions ι (m k))
    {base : ℝ}  (hb : 0 < base)
    (hs : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ ((data n k).V 0)) atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k =>
      (Nat.factorial (r+1) : ℝ) / (Fintype.card (S n) * (m k : ℝ) ^ (r+1)) *
        finrank ℂ (data n k).P) atTop (𝓝 (canonical n)))
    (lengthWeight : ι → ℝ) (hw : ∀ v, 0 < lengthWeight v)
    {C : ι → ℕ → Type}
    (marked : ∀ v n, Finset (C v n))
    (sheets : ∀ v n, C v n → Finset (S n))
    (e deg : ∀ v n, C v n → ℕ)
    (hdis : ∀ v n, (marked v n : Set (C v n)).PairwiseDisjoint (sheets v n))
    (hcard : ∀ v n c, c ∈ marked v n →
      (sheets v n c).card = e v n c * deg v n c)
    (hcycle : ∀ v n c, c ∈ marked v n →
      ∀ x ∈ sheets v n c, (σ v n ^ e v n c) x = x)
    (hmark : ∀ v n c, c ∈ marked v n →
      MarkedIndex (orderOf (z v)) (lengthWeight v) (e v n c))
    (leading : ι → ℝ)
    (hilbert : ∀ n v, ∃ p : Polynomial ℝ, p.natDegree ≤ r ∧
      p.coeff r = leading v * (↑(∑ c ∈ marked v n, e v n c * deg v n c : ℕ) : ℝ) ∧
      ∀ᶠ k in atTop, (finrank ℂ ((data n k).W v) : ℝ) = p.eval (m k : ℝ)) : StageGeometry (p := p) T b ρ D f canonical

variable {p : ℕ} [Fact p.Prime] {G A L V : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [NormedRing A] [NormedAlgebra ℚ_[p] A]
  [CompleteSpace A] [FiniteDimensional ℚ_[p] A]
  [LieRing L] [LieAlgebra ℚ L] [IsSemisimple ℚ L]
  [Algebra ℚ A] [IsScalarTower ℚ ℚ_[p] A]
  [LieRing V] [LieAlgebra ℚ_[p] V] [IsSemisimple ℚ_[p] V] [Module.Finite ℚ_[p] V]

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] [SecondCountableTopology ℚ_[p]]
    [ZeroDimensionalSpace G]
theorem geometry_boundary [SecondCountableTopology G] (ρ : G →* Aˣ) (he : Topology.IsEmbedding (fun g => (ρ g : A)))
    (hr : 0 < (expSeries ℚ_[p] A).radius)
    (H : Subgroup G) (T : ℕ → Subgroup G) (op : ∀ j, IsOpen (T j : Set G))
    (anti : Antitone T) (eq : (⋂ j, (T j : Set G)) = (H : Set G))
    (u : V →ₗ[ℚ_[p]] A) (br : ∀ x y, u ⁅x,y⁆ = u x * u y - u y * u x)
    (range : LinearMap.range u = curveSpace ℚ_[p] ρ ⊤)
    (f : L →ₗ[ℚ] A) (hbr : ∀ x y, f ⁅x,y⁆ = f x * f y - f y * f x)
    (span : Submodule.span ℚ_[p] (Set.range f) = curveSpace ℚ_[p] ρ ⊤)
    (growth : Tendsto (fun j => (T j).index) atTop atTop)
    (dense : Dense {g : G | ∃ a : L ≃ₗ⁅ℚ⁆ L, ∀ x, f (a x) = adjointMatrix ρ g (f x)}) :
    ∀ᶠ b in atTop,
      (∀ n (g : T b), g.val ∈ retainedKernel ρ f (rationalCore p ρ H f hbr span) →
        ∀ q : T b ⧸ (T (b+n)).comap (T b).subtype, g • q = q) ∧
      ∀ v, StageGeometry (p := p) T b ρ (rationalCore p ρ H f hbr span) f v → LoopBoundary v := by
  filter_upwards [common_stage ρ he hr H T op anti eq u br range f hbr span growth dense] with b st
  refine ⟨st.1,?_⟩
  intro v h
  cases h with
  | ofFiber z σ γ act identify w ha equiv inj compat hm hmpos data hb hs ht weight hw marked sheets e deg dis card cyc mark lead hilb =>
    obtain ⟨pos,grow,loops⟩ := st.2 z σ γ act identify w ha equiv inj compat
    exact LoopBoundary.tower hm hmpos _ pos grow data hb hs ht z weight hw marked sheets e deg
      σ dis card cyc mark loops lead hilb
end Q473Plus.Volume
