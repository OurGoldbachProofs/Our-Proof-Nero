import Q473Plus.Exact.CornerLog
namespace Q473Plus.Exact
open Module Matrix Filter Topology NormedSpace Q473Plus.Cad
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))
    (P : Module.End ℚ_[p] (N → ℚ_[p]))
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000
theorem corner_apply (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (g : H) (x : LinearMap.range P) :
    (cornerAction H P g⁻¹ x).val = transposeDual H g x.val := by
  change P (rationalTranspose H g⁻¹ x.val) = _
  rw [comm,corner_fix P x proj]
  rfl

noncomputable def cornerRepresentation (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x)) :
    H →* CornerEnd P where
  toFun g := cornerAction H P g⁻¹
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [corner_apply H P proj comm,map_one]
    rfl
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (cornerAction H P (g*h)⁻¹ x).val =
      (cornerAction H P g⁻¹ (cornerAction H P h⁻¹ x)).val
    rw [corner_apply H P proj comm,corner_apply H P proj comm,
      corner_apply H P proj comm,map_mul,mul_apply_eq_comp]

theorem corner_shrink [CompactSpace H] (proj : ∀ x, P (P x) = P x)
    (comm : ∀ g x, P (rationalTranspose H g x) = rationalTranspose H g (P x))
    (fixes : ∀ g ∈ ⋂ n, closedLevel H n, ∀ x, rationalTranspose H g (P x) = P x)
    (U : Set (CornerEnd P)) (hu : U ∈ 𝓝 1) :
    ∀ᶠ n in atTop, ∀ g ∈ closedLevel H n, cornerRepresentation H P proj comm g ∈ U := by
  obtain ⟨B,sub,op,one⟩ := mem_nhds_iff.mp hu
  have c : Continuous (cornerRepresentation H P proj comm) :=
    (cornerAction_continuous H P).comp continuous_inv
  have h : (⋂ n, closedLevel H n) ⊆ (cornerRepresentation H P proj comm) ⁻¹' B := by
    intro g hg
    change cornerAction H P g⁻¹ ∈ B
    rw [cornerAction_fixed H P proj fixes]
    · exact one
    · rw [← residual_set] at hg ⊢
      exact (residualGroup H).inv_mem hg
  obtain ⟨k,hk⟩ := exists_subset_nhds_of_compactSpace (V := closedLevel H)
    (fun i j => ⟨max i j,closedLevel_anti H (le_max_left i j),closedLevel_anti H (le_max_right i j)⟩)
    (fun _ => isClosed_closure) ((op.preimage c).mem_nhdsSet.mpr h)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact fun g hg => sub (hk (closedLevel_anti H hn hg))
end Q473Plus.Exact
