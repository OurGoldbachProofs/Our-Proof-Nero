import Q484.HeightGrid.SiteNetwork
import Q484.Criterion.PathEntry
import Q484.Criterion.PathMass
namespace Q484.HeightGrid
open Q484.Criterion Q484.Readout Q484.Tensor Q484.Spectral Polynomial Real
variable {F L V N X Y : Type} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra L F] [FiniteDimensional L F] [Algebra L ℂ]
  [Fintype N] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

structure SitePaths (places : Finset V) (t m : ℕ) (weight : ℝ)
    (model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ)
    (value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ)
    (base overhead β : ℝ) where
  S : Type
  [fs : Fintype S]
  B : S → Type
  [fb : ∀ i, Fintype (B i)]
  A : Type
  [na : Nonempty A]
  [nl : Nonempty (↥places × N × (F →ₐ[L] ℂ))]
  σ : Type
  reindex : ((Fin t → X) × (Fin t → Y)) ≃ (∀ i, B i)
  I : Type
  [fi : Fintype I]
  steps : ℕ
  r : ℕ
  z : σ → ℂ
  mask : σ → Option Bool
  masked : ∀ i b, mask i = some b → z i = if b then 1 else 0
  left : (↥places × N × (F →ₐ[L] ℂ)) → X × Y → I → σ
  right : (↥places × N × (F →ₐ[L] ℂ)) → X × Y → I → σ
  fst : (↥places × N × (F →ₐ[L] ℂ)) → X × Y → I → Fin steps → σ
  snd : (↥places × N × (F →ₐ[L] ℂ)) → X × Y → I → Fin steps → σ
  he : ∀ k j, (∑ i, z (left k j i) * z (right k j i) *
      ∏ h, z (fst k j i h) * z (snd k j i h)) = model k.1.val k.2.1 k.2.2 j.1 j.2
  hm : m ≤ r*(1 + t*(2 + 2*steps))
  φ : A → ((∀ i, B i) → ℂ) → ℝ
  χ : A → ∀ n : ℕ, ((∀ i, Fin n → B i) → ℂ) → ℝ
  mult : ∀ b n U, χ b n (sitePower n U) = (φ b U)^n
  sumSites : ∀ b, SiteSum B (PairedIndex r (1 + t*(2 + 2*steps)) (↥places × N × (F →ₐ[L] ℂ))) (φ b)
  powSites : ∀ b (n u : ℕ), SiteSum (fun i => Fin n → B i) (Fin (n * u + 1)) (χ b n)
  D : ℝ
  hD : 0 < D
  hb : 0 ≤ base
  ho : D * (log (Fintype.card (PairedIndex r (1 + t*(2 + 2*steps)) (↥places × N × (F →ₐ[L] ℂ)))) / log 2) ≤ overhead
  hv : ∀ Z, value Z = ⨆ b, D * (log (φ b (fun j => (Z (reindex.symm j) : ℂ))) / log 2)
  bound : ℝ
  hw : weight + 2 / (2 : ℝ)^r ≤ bound
  hw' : weight ≤ 2^r
  hb' : 1 ≤ bound
  hz : ∀ i, ‖z i‖ + 2 / (2 : ℝ)^r ≤ bound
  hr : ∀ i, ‖z i‖ ≤ 2^r
  budget :
    let mass := (Fintype.card (↥places × N × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card I : ℝ)^t
    let d := (1 + t*(2 + 2*steps))
    Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * ((d : ℝ) * (2 / (2 : ℝ)^r) * bound^d))) +
      Real.sqrt (Fintype.card ((Fin t → X) × (Fin t → Y))) *
      (2 * (mass * (2 * (2 * (r : ℝ) + 1))^d) / (2 : ℝ)^m) ≤ β
  degenerate : ∀ u v : (↥places × N × (F →ₐ[L] ℂ)) ⊕ σ → Fin (2*r+1) → ℤ,
    (∀ i j, (u i j).natAbs < 2 ∧ (v i j).natAbs < 2) →
    (∀ i b, mask i = some b → ∀ y : ℂ, y ≠ 0 →
      radixEval r (fun i => gaussianDigit r (u i) (v i)) y (MvPolynomial.X (.inr i)) =
        if b then 1 else 0) →
    ∃ (p : PairedIndex r (1 + t*(2 + 2*steps)) (↥places × N × (F →ₐ[L] ℂ)) → X × Y → ℂ[X])
      (e : PairedIndex r (1 + t*(2 + 2*steps)) (↥places × N × (F →ₐ[L] ℂ)) → ℕ),
      (∀ k i, (p k i).natDegree ≤ e k) ∧
      (∀ k : Fin (2*r*(1 + t*(2 + 2*steps))+1) × (↥places × N × (F →ₐ[L] ℂ)), ∀ j, (p (.inl k) j).eval 0 =
        radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (pathEntry left right fst snd k.2 j)) ∧
      (∀ k : Fin (2*r*(1 + t*(2 + 2*steps))+1) × (↥places × N × (F →ₐ[L] ℂ)), ∀ j, (p (.inr k) j).eval 0 =
        star (radixEval r (fun i => gaussianDigit r (u i) (v i)) (radixNode k.1) (pathEntry left right fst snd k.2 j))) ∧
      (∀ b k, ∀ w : ℂ, w ≠ 0 →
        D * (log (φ b (fun j => ∏ i, (p k ((reindex.symm j).1 i,(reindex.symm j).2 i)).eval w))
          / log 2) ≤ base)


set_option maxHeartbeats 1800000 in
theorem SitePaths.network [DecidablePred (pairedProlongation (F := F) L)]
    {places : Finset V} {t m : ℕ} {weight : ℝ}
    {model : V → N → (F →ₐ[L] ℂ) → X → Y → ℂ}
    {value : (((Fin t → X) × (Fin t → Y)) → ℝ) → ℝ}
    {base overhead β : ℝ} (s : SitePaths places t m weight model value base overhead β)
    (lift : V → N → F)
    (valid : ∀ v ∈ places, ∀ i, ∀ τ ∈ Finset.univ.filter (pairedProlongation (F := F) L),
      ‖τ (lift v i)‖ ≤ weight) :
    Nonempty (SiteNetwork places t m lift model value base overhead β) := by
  letI := s.fs
  letI := s.fb
  letI := s.na
  letI := s.nl
  letI := s.fi
  let w := fun k : ↥places × N × (F →ₐ[L] ℂ) => k.2.2 (lift k.1.val k.2.1)
  have hw (k : ↥places × N × (F →ₐ[L] ℂ)) : ‖w k‖ ≤ weight :=
    valid k.1.val k.1.property k.2.1 (k.2.2.restrictScalars ℚ)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, pairedProlongation_good k.2.2⟩)
  refine ⟨{ S := s.S, B := s.B, A := s.A, σ := (↥places × N × (F →ₐ[L] ℂ)) ⊕ s.σ
            reindex := s.reindex, d := 1 + t*(2 + 2*s.steps), r := s.r
            z := Sum.elim w s.z, hm := s.hm, a := pathWeight s.σ
            mask := Sum.elim (fun _ => none) s.mask
            masked := by
              rintro (k|i) b hb
              · cases hb
              · exact s.masked i b hb
            T := pathEntry s.left s.right s.fst s.snd
            ha := pathWeight_eval w s.z
            hT := fun k j => (pathEntry_eval s.left s.right s.fst s.snd w s.z k j).trans (s.he k j)
            degree := pathEntry_degree t s.left s.right s.fst s.snd
            φ := s.φ, χ := s.χ, mult := s.mult, sumSites := s.sumSites, powSites := s.powSites
            D := s.D, hD := s.hD, hb := s.hb, ho := s.ho, hv := s.hv, bound := s.bound
            mass := (Fintype.card (↥places × N × (F →ₐ[L] ℂ)) : ℝ) * (Fintype.card s.I : ℝ)^t
            hM := by positivity
            hb' := s.hb', hz := ?_, hr := ?_, hmass := ?_, budget := s.budget
            degenerate := fun u v hu fix => s.degenerate u v hu (fun i b => fix (.inr i) b) }⟩
  · rintro (k|i)
    · exact (add_le_add (hw k) le_rfl).trans s.hw
    · exact s.hz i
  · rintro (k|i)
    · exact (hw k).trans s.hw'
    · exact s.hr i
  · intro x Q
    simp only [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    exact networkPolynomial_mass (t := t) (fun k => Sum.inl k)
      (fun k j i => Sum.inr (s.left k (x j) i)) (fun k j i => Sum.inr (s.right k (x j) i))
      (fun k j i h => Sum.inr (s.fst k (x j) i h))
      (fun k j i h => Sum.inr (s.snd k (x j) i h))

end Q484.HeightGrid


