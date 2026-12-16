import Q484.HeightGrid.Residual
import Q484.HeightGrid.Degree
import Q484.Criterion.SampleLifts

namespace Q484.HeightGrid
open NumberField Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor Q484.Spectral MvPolynomial
noncomputable section
variable {I J F X Y : Type} [Field F] [NumberField F]
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [DecidableEq X] [Fintype Y]
variable (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

set_option maxHeartbeats 1800000 in
theorem marked_local_data {E : Type} [Field E] [CharZero E] (x : MarkParam I J → E)
    (s : Finset (Ideal (RingOfIntegers F)))
    (R : Ideal (RingOfIntegers F) → Subring F)
    (K : ↥s → Type) [∀ v, NormedField (K v)] [∀ v, CharZero (K v)]
    (σ : ∀ v, F →ₐ[ℚ] K v) (hσ : ∀ v, DenseRange (σ v))
    (ultra : ∀ v, ∀ x y : K v, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hr : ∀ v, ∀ b : F, ‖σ v b‖ ≤ 1 → b ∈ R v.val)
    (t d : ℕ)
    (P : Ideal (RingOfIntegers F) → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)
    (b : ℕ) (hdeg : b + fixedDegree row col r f a ≤ d) (hp : ∀ v : ↥s, ∀ i j w, (MvPolynomial.map (σ v).toRingHom
      (P v.val i j w)).totalDegree ≤ b)
    (z : ∀ v, MarkParam I J → K v) (hz : ∀ v, ∃ ι : E →ₐ[ℚ] K v, z v = ι ∘ x)
    (A : Matrix X Y F) (B δ : ↥s → ℝ)
    (hB : ∀ v, 1 ≤ B v) (hd : ∀ v, 0 < δ v) (hδ : ∀ v, δ v ≤ B v)
    (hf : ∀ v i j, ‖σ v (A i j)‖ ≤ B v)
    (original : ∀ v, X → Y → Word I J r → K v)
    (hA : ∀ v i j, σ v (A i j) = ∑ w, original v i j w *
      pureCoordinates (2*r) (direction I J (K v)) w)
    (he : ∀ v i j w, ‖original v i j w -
      eval (z v) (MvPolynomial.map (σ v).toRingHom (P v.val i j w))‖ ≤ δ v)
    (q : ℕ) (ξ : F) (bound : ↥s → ℝ) (hm : ∀ v, 0 < bound v)
    (hsize : ∀ (v : ↥s) u ij,
      ‖σ v (markedPaths row col r f a t d (P v.val) u ij)‖ ≤ bound v)
    (hscale : ∀ v, ‖σ v ξ‖ * (δ v * B v ^ t) ≤ ‖σ v ((2 : F) ^ q)‖) 
    (hs : ∀ v ∈ s, v.IsMaximal)
    (loc : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → ∀ z u : RingOfIntegers F,
      u ∉ m → algebraMap (RingOfIntegers F) F z / algebraMap (RingOfIntegers F) F u ∈ R m)
    (valid : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F → Prop)
    (select : ∀ v ∈ s, ∀ i, ∀ b : F, ∃ z, z - b ∈
      sampleShift q R (markedPaths row col r f a t d (P v) i) ∧ valid v i z)
    (hξ : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      localMultiple (2 ^ q) (R m : Set F) ξ)
    (hint : ∀ m : Ideal (RingOfIntegers F), m.IsMaximal → m ∉ s →
      ∀ ij : (Fin t → X) × (Fin t → Y), pathTensor A ij.1 ij.2 ∈ R m) :
    ∃ data : LocalData (aeval (projectMarks x) f) F ((Fin t → X) × (Fin t → Y)) q R,
      data.A = (fun ij => pathTensor A ij.1 ij.2) ∧ data.ξ = ξ ∧ data.s = s ∧
      ∃ lift : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F,
        data.X = rawTraceArray s (fun _ => Finset.univ) ξ (fun ij => pathTensor A ij.1 ij.2)
          lift (fun m => markedPaths row col r f a t d (P m)) ∧
        ∀ v ∈ s, ∀ i, valid v i (lift v i) := by
  classical
  have hc : ∃ c : Ideal (RingOfIntegers F) → (MarkParam I J → Fin (t*d+1)) → F,
      aeval (projectMarks x) f = 0 → ∀ m ∈ s, m.IsMaximal → ∀ ij : (Fin t → X) × (Fin t → Y),
        localMultiple (2 ^ q) (R m : Set F)
          (ξ * (pathTensor A ij.1 ij.2 - ∑ u, c m u * markedPaths row col r f a t d (P m) u ij)) := by
    by_cases h : aeval (projectMarks x) f = 0
    · have hz' (v : ↥s) : aeval (projectMarks (z v)) f = 0 := by
        obtain ⟨ι, hv⟩ := hz v
        have hmap : ι.comp (aeval (projectMarks x)) = aeval (projectMarks (z v)) := by
          ext i
          simp [hv, projectMarks]
        rw [← hmap, AlgHom.comp_apply, h, map_zero]
      obtain ⟨c,hc⟩ := marked_residual row col r f a s R K σ hσ ultra hr t d P
        (fun v i j => (contract_degree row col r f a (σ v).toRingHom (P v.val i j)
          b (hp v i j)).trans hdeg) z hz' A B δ hB hd hδ hf original hA he q ξ bound hm hsize hscale
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun heq => (h heq).elim⟩
  obtain ⟨c,hc⟩ := hc
  obtain ⟨lift,hzero,hcong,hvalid⟩ := sample_grid_lifts q ξ s R
    (fun m => markedPaths row col r f a t d (P m)) hs loc valid select c
  exact ⟨{
    L := MarkParam I J → Fin (t*d+1)
    s := s
    samples := fun _ => Finset.univ
    ξ := ξ
    A := fun ij => pathTensor A ij.1 ij.2
    lift := lift
    T := fun m => markedPaths row col r f a t d (P m)
    c := c
    D := fun m v i => sampleDenominator (R m) (markedPaths row col r f a t d (P v) i)
    hden := fun _ _ _ _ _ _ _ hb j => hb j
    hzero := fun m hm' v hv hne i _ => hzero m hm' v hv hne i
    hcong := fun m hs hm' i _ => hcong m hs hm' i
    hres := hc
    hξ := hξ
    hA := hint
  }, rfl, rfl, rfl, lift, rfl, hvalid⟩

end
end Q484.HeightGrid

