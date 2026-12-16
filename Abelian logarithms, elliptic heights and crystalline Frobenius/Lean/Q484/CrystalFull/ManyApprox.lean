import Q484.CrystalFull.ManyLeft
namespace Q484.CrystalFull
open Q484.Crystal Filter Topology
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]

/-- The same continuous operator works for every stopped lattice,
and transports the actual period matrices to an arbitrary fixed sample. -/
theorem simultaneous_transport (h : ℕ) (F : Frame ℂ) (U B : σ → Frame ℂ)
    (hf : F.det ≠ 0) (he : ∀ i, F.det = (U i).det) (hb : ∀ i, (B i).det = 1) :
    ∃ T : (Words σ h → ℂ) →L[ℂ] (Words σ h → ℂ),
      T (pairColumn h F U) = pairColumn h F (fun i => F * B i) ∧
      ∀ W : Submodule ℂ (Words σ h → ℂ),
        (∀ s : σ, ∀ M : Frame ℂ, M.det = 1 → ∀ x ∈ W,
          tensorOp (2*h) (leftAt s M) x ∈ W) → ∀ x ∈ W, T x ∈ W := by
  let A (s : Finset σ) := fun i => if i ∈ s then F * B i else U i
  have patch (s : Finset σ) :
      ∃ T : (Words σ h → ℂ) →L[ℂ] (Words σ h → ℂ),
        T (pairColumn h F U) = pairColumn h F (A s) ∧
        ∀ W : Submodule ℂ (Words σ h → ℂ),
          (∀ t : σ, ∀ M : Frame ℂ, M.det = 1 → ∀ x ∈ W,
            tensorOp (2*h) (leftAt t M) x ∈ W) → ∀ x ∈ W, T x ∈ W := by
    induction s using Finset.induction_on with
    | empty => exact ⟨ContinuousLinearMap.id ℂ _,by simp [A],fun W _ x hx => hx⟩
    | @insert i s hi ih =>
      obtain ⟨T,ht,hw⟩ := ih
      let M := F * B i * (U i)⁻¹
      have hu : (U i).det ≠ 0 := (he i) ▸ hf
      obtain ⟨hd,hm⟩ := pureTransport F (U i) (B i) (he i) hu (hb i)
      have eq : Function.update (A s) i (M * A s i) = A (insert i s) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [A,M,hi,hm]
        · simp [A,hj,Function.update_of_ne]
      refine ⟨(tensorCLM (2*h) (leftAt i M)).comp T,?_,?_⟩
      · rw [ContinuousLinearMap.comp_apply,ht,tensorCLM_apply]
        change tensorOp (2*h) (leftAt i M) (tensorPower (2*h) (pairEntry F (A s))) = _
        rw [tensorOp_power,left_entry,eq]
        rfl
      · exact fun W hs x hx => hs i M hd _ (hw W hs x hx)
  simpa [A] using patch Finset.univ

theorem simultaneous_approximation (h : ℕ) :
    ∃ S : Finset (Fin 5 → ℤ), ∀ (F : Frame ℂ) (U B : σ → Frame ℂ),
      F.det ≠ 0 → (∀ i, F.det = (U i).det) → (∀ i, (B i).det = 1) →
      ∀ (W : ℕ → Submodule ℂ (Words σ h → ℂ)),
      (∀ᶠ n in atTop, ∀ s : σ, ∀ z ∈ S, ∀ x ∈ W n,
        tensorOp (2*h) (leftAt s (fiveShears (fun j => (z j : ℂ)))) x ∈ W n) →
      ∀ v : ℕ → Words σ h → ℂ, (∀ᶠ n in atTop, v n ∈ W n) →
      Tendsto v atTop (𝓝 (pairColumn h F U)) →
      ∃ w : ℕ → Words σ h → ℂ, (∀ᶠ n in atTop, w n ∈ W n) ∧
        Tendsto w atTop (𝓝 (pairColumn h F (fun i => F * B i))) := by
  obtain ⟨S,hS⟩ := many_left_tests σ h
  refine ⟨S,?_⟩
  intro F U B hf he hb W hw v hv hlim
  obtain ⟨T,ht,hstable⟩ := simultaneous_transport h F U B hf he hb
  refine ⟨T ∘ v,?_,?_⟩
  · filter_upwards [hw,hv] with n hn hnv
    exact hstable _ (hS _ hn) _ hnv
  · rw [← ht]
    exact (T.continuous.tendsto _).comp hlim

end
end Q484.CrystalFull
