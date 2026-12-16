import Q484.MovingCompare.OrbitPaperBudget
import Q484.MovingCompare.PassiveScale
import Q484.MovingCompare.ProperCount
import Q484.Tensor.CapacityLimits
import Q484.Tensor.CapacityH

namespace Q484.MovingCompare

private theorem variable_pad_word {Ξ : Type} (word : List Ξ) (cost : Ξ → ℕ)
    {padding X : ℕ} {R C C' : ℝ} (hR : 0 < R) (hC : 0 ≤ C)
    (hcost : ∀ a ∈ word, (cost a : ℝ) * R^3 ≤ X * C)
    (hlen : (word.length : ℝ) ≤ C' * R) (hpad : (padding : ℝ) * R^2 ≤ X) :
    (((if word.isEmpty then padding else 0) + (word.map cost).sum : ℕ) : ℝ) *
      R^2 ≤ X * (1+C*C') := by
  have hs : ((word.map cost).sum : ℝ) * R^3 ≤ word.length * ((X : ℝ) * C) := by
    clear hlen
    induction word with
    | nil => simp
    | cons a w ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      rw [add_comm ((cost a : ℝ) * R^3)]
      exact add_le_add (ih (fun z hz => hcost z (List.mem_cons_of_mem _ hz)))
        (hcost a (by simp))
  have ht : ((word.map cost).sum : ℝ) * R^2 ≤ (X : ℝ) * (C*C') := by
    apply le_of_mul_le_mul_right _ hR
    rw [mul_assoc, ← pow_succ]
    refine hs.trans ((mul_le_mul_of_nonneg_right hlen (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  have hp : ((if word.isEmpty then padding else 0 : ℕ) : ℝ) * R^2 ≤ X := by
    split
    · exact hpad
    · simp
  rw [Nat.cast_add, add_mul, mul_add, mul_one]
  exact add_le_add hp ht


open Q484.Smooth Q484.Stopping Q484.Compression Q484.Scales Filter Real
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private theorem variable_weak_cap {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (d : ℕ) {η : ℝ} (hη : 0 < η) (B B' : ℝ) (hb : 0 ≤ B) (hb' : 0 ≤ B') :
    ∀ᶠ i in atTop,
    ∀ {w : ℕ}, w ≤ d^k →
    ∀ {C Q idx f H : ℕ}, 0 < idx → 0 < f → f ≤ auxU k (m i) →
      C * (idx * (m i ^ k)^w) = (m i ^ k)^(d^k) →
      (Q:ℝ)/idx ≤ (2:ℝ)^w * exp (-(η/2 * log (D i))) →
    let dim := H*(m i ^ k)^(d^k*f)
    let pad := (C*(m i ^ k)^w*Q)^f * tileRows idx Q ^ f * H - dim

    ∃ q : ℕ, (waveIndices (gridY (m i))).card * q ≤ dim / (4*(auxU k (m i))^500) ∧
    ∀ {Ξ : Type} (word : List Ξ) (model cost : Ξ → ℕ),
      (∀ a ∈ word, (model a:ℝ) * smoothR (m i)^3 ≤ dim * B) →
      (∀ a ∈ word, (cost a:ℝ) * smoothR (m i)^3 ≤ dim * B) →
      (word.length:ℝ) ≤ B' * smoothR (m i) →
      (word.map model).sum ≤ q ∧ ((if word.isEmpty then pad else 0) + (word.map cost).sum) ≤ q := by
  have hA : 0 < 8*(1+B*B') := by positivity
  filter_upwards [eventual_pad_size h hk (d^k) hη,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1),
    ((U_top hk).comp h.m_top).eventually (eventually_ge_atTop 1),
    (h.U_R k ((500:ℕ):ℝ) (show (0:ℝ) < 1 by norm_num)).def (one_div_pos.mpr hA)] with i hs hr hu hlim
  intro w hw C Q idx f H hi hf hfu hfreq hbudget dim pad
  let R := smoothR (m i)
  let u := auxU k (m i)
  change 1 ≤ R at hr
  have hp : 0 < R := zero_lt_one.trans_le hr
  have hup : 0 < u := hu
  have hc : 8*(1+B*B')*(u:ℝ)^500 ≤ R := by
    have hn : 0 ≤ (auxU k (m i):ℝ)^((500:ℕ):ℝ) := by positivity
    rw [Real.rpow_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,
      abs_of_nonneg (smoothR_pos _).le,one_div,inv_mul_eq_div] at hlim
    have hlim' := (le_div_iff₀ hA).mp hlim
    rw [mul_comm]
    rw [Real.rpow_natCast] at hlim'
    exact hlim'
  have ht := pad_budget hi hf hp hbudget (hs w f hw hf hfu)
  have hpad : (pad:ℝ) * R^2 ≤ dim :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by decide : 2 ≤ 30)) (Nat.cast_nonneg pad)).trans
      (pad_card (H := H) hr hi hfreq ht)
  let q := ⌊(dim:ℝ)*(1+B*B')/R^2⌋₊
  have hq : (q:ℝ)*R^2 ≤ dim*(1+B*B') :=
    (le_div_iff₀ (by positivity : 0 < R^2)).mp (Nat.floor_le (by positivity))
  refine ⟨q,?_,?_⟩
  · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 4*u^500)).mpr
    have hw := coordinate_grid_wave_card (m i) hr
    have he : ((waveIndices (gridY (m i))).card:ℝ)*q*(4*(u:ℝ)^500) ≤ dim := by
      apply le_of_mul_le_mul_right _ hp
      calc
        _ ≤ 2*R*q*(4*(u:ℝ)^500)*R := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hw (by positivity)) (by positivity)) hp.le
        _ = (q:ℝ)*R^2*(8*(u:ℝ)^500) := by ring
        _ ≤ dim*(1+B*B')*(8*(u:ℝ)^500) := mul_le_mul_of_nonneg_right hq (by positivity)
        _ = (dim:ℝ)*(8*(1+B*B')*(u:ℝ)^500) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hc (by positivity)
    exact_mod_cast he
  · intro Ξ word model cost hm hcost hl
    have hbound (c : Ξ → ℕ) (hh : ∀ a ∈ word, (c a:ℝ)*R^3 ≤ dim*B) :
        (if word.isEmpty then pad else 0) + (word.map c).sum ≤ q :=
      Nat.le_floor ((le_div_iff₀ (by positivity : 0 < R^2)).mpr (variable_pad_word word c hp hb hh hl hpad))
    exact ⟨(Nat.le_add_left _ _).trans (hbound model hm),hbound cost hcost⟩


open Q484.Tensor

set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

theorem eventual_orbit_variable_budget {m D : ℕ → ℕ} (scale : PaperScale m D)
    {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η)
    (C B₁ : ℝ) (hb₁ : 0 ≤ B₁) :
    ∀ᶠ i in atTop,
    let b := d^k
    let f := ⌈X (m i)^3⌉₊^k
    let n := b*f
    let N := m i ^ k
    let U := auxU k (m i)
    let R := smoothR (m i)
    let x := gridY (m i)
    let s := gridS k (m i)
    ∀ {H w idx c : ℕ} (v : Fin w → Fin b → ℤ) {a : ℝ},
    0 < w → w ≤ b → (∀ j, v j ≠ 0) → 0 ≤ a → 0 < idx →
    c*(idx*N^w) = N^b → 0 < H → H*N^n ≤ 2^(U/2) → log H ≤ C*f*log R →
    (D i:ℝ)^(η + 2*a*k*w) * (∏ j, ‖v j‖) ≤ idx →
    let q := sideMultiplier (fun j => ‖v j‖) (D i) (2*a*k) η
    let dim := H*N^n
    let pad := (c*N^w*(∏ j,q j))^f * tileRows idx (∏ j,q j)^f * H - dim
    let r := coordinateRank H n N s x ((dim:ℝ) / R^10)
    ∃ cap : ℕ,
    (∀ {Ω : Type} (word : List Ω) (model size : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ)*R^3 ≤ dim*(1+B₁)) →
      (∀ a ∈ word, (size a:ℝ)*R^3 ≤ dim*(1+B₁)) →
      (word.length:ℝ) ≤ ((k*(3*2^k):ℕ):ℝ)*R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0)+(word.map size).sum) ≤ cap) ∧
    ∀ a' : ℕ, 0 < a' → (Fin a' ≃ sliceData H n N s) →
      LetterVolume (n*s) a' U ((c*N^w*(∏ j,q j))^f)
        (tileRows idx (∏ j,q j)^f) H (r + (waveIndices x).card * (cap+cap)) := by
  have hk' : 0 < k := by omega
  filter_upwards [full_scale scale k, slice_grid_lower scale hk' (d^k),
    eventual_tile_size scale hk' (d^k) 300 hη,
    eventual_passive scale k (d^k) hη (2*C+((d^k:ℕ):ℝ)*21),
    variable_weak_cap scale hk' d hη (1+B₁) ((k*(3*2^k):ℕ):ℝ) (by positivity) (by positivity),
    eventual_rank_family scale hk' 1 0, scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1),
    ((U_top hk').comp scale.m_top).eventually (eventually_ge_atTop 2)]
    with i hfull hgrid htile hpass hweak hfamily hm hD hu
  intro b f n N U R x s H w idx c v a hw hwb hv ha hi hfreq hh hdim hlog hbudget q dim pad r
  have hf : 0 < f := hfull.1
  have hfu : f ≤ U := hfull.2.1
  have hN : 0 < N := pow_pos hm _
  have hU : 2 ≤ U := hu
  obtain ⟨hq,hq'⟩ := coordinate_side_budget v hw hv
    (by exact_mod_cast hD : (1:ℝ) ≤ D i) (by positivity : 0 ≤ 2*a*k) hη.le hi hbudget
  have ht := tile_budget hi hf (hf.trans_le hfu) hq' (htile w f hwb hf hfu)
  obtain ⟨cap,hcap,hall⟩ := hweak (H := H) hwb hi hf hfu hfreq hq'
  refine ⟨cap,hall,?_⟩
  intro a' ha' data
  have hg : 2^s*n*2*U^300 ≤ 2^s*(N/2^s) := hgrid
  have hn : 0 < n := Nat.mul_pos (pow_pos hd k) hf
  have hdiv : 0 < N / 2^s := by
    have hU' : 0 < U := by omega
    have hpos : 0 < 2^s*(N/2^s) := lt_of_lt_of_le (by positivity) hg
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hpos
    exact (lt_irrefl _ hpos)
  have hs := slice_log_card (b := b) (L := ⌈X (m i)^3⌉₊) (k := k) (s := s) (R := R)
    (N := N) (by simp only [s,N,R,gridS,Nat.cast_pow]) hfull.2.2.2 hN hh hdiv data
  have hs' : log a' ≤ log H + (b:ℝ)*f*21*log R := by
    simpa only [f,Nat.cast_pow] using hs
  have haux := hpass w f a' H hwb hf (by
    change log a' + log H ≤ (2*C+(b:ℝ)*21)*f*log R
    linarith only [hs',hlog])
  apply tile_volume hN hh ha' hU hi (Finset.prod_pos fun j _ => hq j)
    hfreq ht hg hdim data hq' haux
  let Y := Fin n → Fin N
  have hcard : Fintype.card (Fin H × Y) = dim := by
    simp only [Y,dim,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  obtain ⟨_,_,hmain,_⟩ := hfamily (H := H) (n := n) (Equiv.refl (Fin H × Y))
    (Function.Embedding.refl Y) (A := (1 : Matrix Y Y ℂ)) (B := 1) (by simp)
    hh hn (hcard.trans_le hdim)
  rw [hcard] at hmain
  exact orbit_cap_rank hU hdim hmain hcap

theorem eventual_orbit_capacity_budget {m D : ℕ → ℕ} (scale : PaperScale m D)
    {d k : ℕ} (hd : 0 < d) (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η)
    (_hη' : η ≤ 1) (c₀ : ℕ) (B₁ : ℝ) (hb₁ : 0 ≤ B₁) :
    ∀ᶠ i in atTop,
    let b := d^k
    let f := ⌈X (m i)^3⌉₊^k
    let n := b*f
    let N := m i ^ k
    let U := auxU k (m i)
    let R := smoothR (m i)
    let x := gridY (m i)
    let s := gridS k (m i)
    let rest := (1+⌈X (m i)^3⌉₊)^k-f
    ∀ {H w idx c t a' : ℕ} {W : Type} [Fintype W]
    (e : ((Fin k → Fin N) × (W × JetIndex t (jetOrder (m i)))) ≃ Fin H)
    (v : Fin w → Fin b → ℤ) {a : ℝ},
    0 < w → w ≤ b → (∀ j, v j ≠ 0) → 0 ≤ a → 0 < idx →
    c*(idx*N^w) = N^b → 0 < H → H*N^n ≤ 2^(U/2) → t ≤ c₀*rest →
    Fintype.card W ≤ m i^(c₀*rest) → 0 < a' → (Fin a' ≃ sliceData H n N s) →
    (D i:ℝ)^(η + 2*a*k*w) * (∏ j, ‖v j‖) ≤ idx →
    let q := sideMultiplier (fun j => ‖v j‖) (D i) (2*a*k) η
    let dim := H*N^n
    let pad := (c*N^w*(∏ j,q j))^f * tileRows idx (∏ j,q j)^f * H - dim
    let r := coordinateRank H n N s x ((dim:ℝ) / R^10)
    ∃ cap : ℕ,
    (∀ {Ω : Type} (word : List Ω) (model size : Ω → ℕ),
      (∀ a ∈ word, (model a:ℝ)*R^3 ≤ dim*(1+B₁)) →
      (∀ a ∈ word, (size a:ℝ)*R^3 ≤ dim*(1+B₁)) →
      (word.length:ℝ) ≤ ((k*(3*2^k):ℕ):ℝ)*R →
      (word.map model).sum ≤ cap ∧ ((if word.isEmpty then pad else 0)+(word.map size).sum) ≤ cap) ∧
      LetterVolume (n*s) a' U ((c*N^w*(∏ j,q j))^f)
        (tileRows idx (∏ j,q j)^f) H (r + (waveIndices x).card * (cap+cap)) := by
  let C : ℝ := (k:ℝ)*k + 3*c₀*(2:ℝ)^k
  filter_upwards [eventual_orbit_variable_budget scale hd hk hη C B₁ hb₁,
    capacity_limits scale (show (0:ℝ) < 1 by norm_num), full_scale scale k,
    scale.m_top.eventually (eventually_ge_atTop 1)] with i h hl hf hm
  intro b f n N U R x s rest H w idx c t a' W _ e v a hw hwb hv ha hi hfreq hh hdim ht hW ha' data hbudget
  let L := ⌈X (m i)^3⌉₊
  have hL : 1 ≤ L := hl.2.2.1
  have hrest : rest ≤ 2^k * L^(k-1) := by
    simpa only [one_mul, show (1:ℕ)+1 = 2 by decide] using proper_count k 1 L hL
  have hmn : 0 ≤ log (m i) := log_nonneg (by exact_mod_cast hm)
  have hlog : log (m i) ≤ (L:ℝ) := by
    refine le_trans ?_ hf.2.2.1
    unfold X Real.logb
    apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr
    exact mul_le_of_le_one_right hmn
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])
  have hf' : log (m i) ≤ (f:ℝ) := hlog.trans (Nat.cast_le.mpr (by
    simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ k by omega)))
  have hrf : (rest:ℝ)*log (m i) ≤ (2:ℝ)^k*f := by
    refine (mul_le_mul (Nat.cast_le.mpr hrest) hlog hmn (Nat.cast_nonneg _)).trans ?_
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ k)]
    exact le_of_eq (by simp only [f,L,Nat.cast_pow])
  have he := capacity_H (c := 1) e ht hh (by simpa only [one_mul] using hW) hl.2.2.2.1
  push_cast at he
  have hg : log H ≤ C*f*log R := by
    refine le_trans ?_ (le_mul_of_one_le_right (by unfold C; positivity) hf.2.2.2)
    unfold C
    linarith only [he, mul_le_mul_of_nonneg_left hf' (by positivity : 0 ≤ (k:ℝ)*k),
      mul_le_mul_of_nonneg_left hrf (by positivity : 0 ≤ 3*(c₀:ℝ))]
  obtain ⟨cap,hword,hvol⟩ := h v hw hwb hv ha hi hfreq hh hdim hg hbudget
  exact ⟨cap,hword,hvol a' ha' data⟩

end Q484.MovingCompare
