import Q484.Scales.ExpLittle
import Q484.Scales.ULimit
import Q484.Scales.Precision
import Q484.Scales.LogScale
import Q484.Scales.Transfer
import Q484.Scales.Height
import Q484.Main.SelectedSequence

namespace Q484.Scales
open Filter Asymptotics Q484.Main
open scoped Topology

/-- Numerical data attached to the actual index, after the auxiliary prime is chosen. -/
structure PaperScale (m D : ℕ → ℕ) : Prop where
  m_top : Tendsto m atTop atTop
  D_top : Tendsto D atTop atTop
  log_R : (fun i => Real.log (smoothR (m i))) =o[atTop] (fun i => Real.log (D i:ℝ))
  log_D : (fun i => Real.log (D i:ℝ)) =o[atTop] (fun i => Real.log (m i:ℝ))

namespace PaperScale
variable {m D : ℕ → ℕ} (h : PaperScale m D)
include h

theorem U_R (k : ℕ) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun i => (auxU k (m i):ℝ)^c) =o[atTop] (fun i => smoothR (m i)^a) :=
  exp_little (F := fun i => (auxU k (m i):ℝ)) (G := fun i => smoothR (m i))
    ((h.m_top.eventually (U_pos k)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (smooth_top.comp h.m_top) ((U_log k).comp_tendsto h.m_top) c ha

theorem R_D (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun i => smoothR (m i)^c) =o[atTop] (fun i => (D i:ℝ)^a) :=
  exp_little (F := fun i => smoothR (m i)) (G := fun i => (D i:ℝ))
    (Eventually.of_forall fun i => smoothR_pos _) (tendsto_natCast_atTop_atTop.comp h.D_top)
    h.log_R c ha

theorem D_m (c : ℝ) {a : ℝ} (ha : 0 < a) :
    (fun i => (D i:ℝ)^c) =o[atTop] (fun i => (m i:ℝ)^a) :=
  exp_little (F := fun i => (D i:ℝ)) (G := fun i => (m i:ℝ))
    ((h.D_top.eventually (eventually_gt_atTop 0)).mono fun _ hi => Nat.cast_pos.mpr hi)
    (tendsto_natCast_atTop_atTop.comp h.m_top) h.log_D c ha

theorem precision_ratio (a c : ℝ) :
    Tendsto (fun i => Real.log (precision a (m i) (D i) * smoothR (m i)^c) /
      Real.log (m i:ℝ)) atTop (𝓝 1) :=
  precision_limit h.m_top h.D_top h.log_D h.log_R a c

theorem modulus_top {k : ℕ} (hk : 0 < k) :
    Tendsto (fun i => m i ^ k) atTop atTop := by
  apply tendsto_atTop_mono' atTop _ h.m_top
  filter_upwards [h.m_top.eventually (eventually_ge_atTop 1)] with i hi
  simpa using Nat.pow_le_pow_right hi hk

end PaperScale

theorem conditioned_scales {κ : Type} [Fintype κ] [DecidableEq κ]
    {e : κ} {x : κ → ℂ} {F : ℕ → Set (κ → ℤ)} {P : ℕ → Finset ℕ}
    {b d p k : ℕ} {j q : ℕ → ℕ} (hb : 0 < b) (hj : ∀ᶠ i in atTop, j i < d)
    (hs : ∀ᶠ i in atTop, ConditionedAt e x (F i) (P i) p k
      (stageSize d (level b d i) (j i)) (q i)) :
    PaperScale (fun i => sampledIndex (F i) (P i) (q i)) (fun i => degree b i (j i)) := by
  let n := fun i => stageSize d (level b d i) (j i)
  let m := fun i => sampledIndex (F i) (P i) (q i)
  have hn : Tendsto n atTop atTop := by
    apply tendsto_atTop_mono' atTop _ (level_top b d)
    filter_upwards [(level_top b d).eventually (eventually_ge_atTop 1)] with i hi
    exact stageSize_ge _ _ _ hi
  have hm : ∀ᶠ i in atTop, n i ≤ m i ∧ m i ≤ 2 * n i := by
    filter_upwards [hs] with i hi
    obtain ⟨_, _, _, hlo, hhi, _⟩ := hi
    exact ⟨hlo, hhi⟩
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono' atTop (hm.mono fun _ h => h.1) hn
  obtain ⟨hll, hl, _⟩ := scale_limits hb hj
  exact ⟨hmt, degree_top_stages hb hj, smooth_log hmt (transfer_loglog hn hm hll),
    transfer_log hn hm hl⟩

theorem selected_scales {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p b d : ℕ} {j q : ℕ → ℕ}
    (hb : 0 < b) (hs : ∀ᶠ i in atTop, SelectedAt k τ U v p b d i (j i) (q i)) :
    let F := fun i => stageSystem k τ U v d (level b d) (cutoff b) i (j i)
    let P := fun i => primeWindowSet (window b i (j i))
    PaperScale (fun i => sampledIndex (F i) (P i) (q i)) (fun i => degree b i (j i)) ∧
      (fun i => Real.log ((2:ℝ)^count b i (j i))) =o[atTop]
        (fun i => Real.log (degree b i (j i) : ℝ)) := by
  intro F P
  have hj := hs.mono fun _ h => h.stage
  exact ⟨conditioned_scales (F := F) (P := P) (q := q) (k := k) (p := p)
    (e := fun _ : Fin k => (Sum.inl () : Letter ι))
    (x := sample k τ U v) hb hj (hs.mono fun _ h => h.sampling),
    height_littleO hb hj⟩

end Q484.Scales
