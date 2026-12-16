import Q484.Signed.CMPointDenNorm
import Q484.Height.BernardiActualLie
import Q484.Height.BernardiNeighborhood
import Q484.Signed.CommonMultiple

namespace Q484.Signed
open Filter Topology Q484.Height
open scoped Classical

private theorem cm_inv_small (p : ℕ) [Fact p.Prime] {G : Type*} [Zero G]
    (l : Filter G) (W : WeierstrassCurve.Affine ℚ) (x y : G → ℚ) (r s : G → ℚ_[p])
    (hr : Tendsto r l (𝓝 0)) (hs : Tendsto s l (𝓝 0))
    (hy : ∀ᶠ A in l, A ≠ 0 → y A ≠ 0)
    (eqn : ∀ᶠ A in l, A ≠ 0 → W.Equation (x A) (y A))
    (er : ∀ᶠ A in l, A ≠ 0 → r A = (x A : ℚ_[p]) / (y A : ℚ_[p]))
    (es : ∀ᶠ A in l, A ≠ 0 → s A = (y A : ℚ_[p])⁻¹) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ A in l, A ≠ 0 → (x A : ℚ_[p]) ≠ 0 ∧ ‖(x A : ℚ_[p])⁻¹‖ < ε := by
  intro ε hε
  let D : G → ℚ_[p] := fun A =>
    1 + W.a₁*r A + W.a₃*s A - W.a₂*r A^2 - W.a₄*r A*s A - W.a₆*s A^2
  have hd : Tendsto D l (𝓝 1) := by
    have c (a : ℚ_[p]) : Tendsto (fun _ : G => a) l (𝓝 a) := tendsto_const_nhds
    simpa [D] using (((((c 1).add ((c W.a₁).mul hr)).add ((c W.a₃).mul hs)).sub
      ((c W.a₂).mul (hr.pow 2))).sub (((c W.a₄).mul hr).mul hs)).sub
      ((c W.a₆).mul (hs.pow 2))
  have hu : Tendsto (fun A => r A^2 / D A) l (𝓝 0) := by
    have ht := (hr.pow 2).div hd one_ne_zero
    rw [zero_pow (by decide : 2 ≠ 0), zero_div] at ht
    exact ht
  have dne : ∀ᶠ A in l, D A ≠ 0 :=
    hd.eventually (continuousAt_id.eventually_ne (show id (1 : ℚ_[p]) ≠ 0 from one_ne_zero))
  filter_upwards [hy, eqn, er, es, dne,
    hu.norm.eventually (gt_mem_nhds (by simpa using hε : ‖(0 : ℚ_[p])‖ < ε))]
    with A ya qa ra sa da small ha
  have ny : (y A : ℚ_[p]) ≠ 0 := by exact_mod_cast ya ha
  have q := (W.equation_iff _ _).mp (qa ha)
  have q' := congrArg (fun t : ℚ => (t : ℚ_[p])) q
  push_cast at q'
  have e : D A = (x A : ℚ_[p]) * r A^2 := by
    unfold D
    rw [ra ha, sa ha]
    field_simp
    linear_combination q'
  have nd : D A ≠ 0 := da
  have nx : (x A : ℚ_[p]) ≠ 0 := by
    intro h
    exact nd (by rw [e, h, zero_mul])
  have inv : (x A : ℚ_[p])⁻¹ = r A^2 / D A := by
    apply (eq_div_iff nd).mpr
    rw [e, inv_mul_cancel_left₀ nx]
  exact ⟨nx,by rw [inv]; exact small⟩

local instance cmSmallPrime (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

variable (W : WeierstrassCurve.Affine ℤ)
  [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
  [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
  [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
  (origin : ∀ q : Nat.Primes, BernardiOrigin W q.val)

include origin in
set_option maxHeartbeats 1200000 in
theorem cm_point_den_small_one (q : Nat.Primes) (ε : ℚ) (hε : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P : (W.map (Int.castRingHom ℚ)).Point,
      m • P ≠ 0 → padicNorm q.val (Nat.sqrt (bernardiX (m • P)).den : ℚ) < ε := by
  let loc := bernardiActualPoint W q.val
  let l := comap loc (𝓝 0)
  have ho := bernardi_actual_origin W q.val (origin q)
  have heq : ∀ᶠ A in l, A ≠ 0 →
      (W.map (Int.castRingHom ℚ)).Equation (bernardiX A) (bernardiY A) := by
    apply Eventually.of_forall
    intro A ha
    cases A with
    | zero => exact (ha rfl).elim
    | some x y h => exact h.1
  have hε' : 0 < (ε : ℝ) := by exact_mod_cast hε
  have near : ∀ᶠ A in l, A ≠ 0 → padicNorm q.val (Nat.sqrt (bernardiX A).den : ℚ) < ε := by
    have small := cm_inv_small q.val l (W.map (Int.castRingHom ℚ)) bernardiX bernardiY
      _ _ ho.2.1 ho.2.2 ho.1 heq (Eventually.of_forall fun _ _ => rfl)
      (Eventually.of_forall fun _ _ => rfl) ((ε : ℝ)^2) (pow_pos hε' 2)
    filter_upwards [small] with A h hA
    obtain ⟨nx,hs⟩ := h hA
    rw [norm_inv] at hs
    let d := Nat.sqrt (bernardiX A).den
    have le : ‖(d : ℚ_[q.val])‖^2 ≤ ‖(bernardiX A : ℚ_[q.val])‖⁻¹ := by
      rw [← one_div,le_div_iff₀ (norm_pos_iff.mpr nx),mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)).trans_eq
        (cm_point_den_padic W A q)
    have hd : ‖(d : ℚ_[q.val])‖ < (ε : ℝ) := by nlinarith [le.trans_lt hs]
    rw [← show ((d : ℚ) : ℚ_[q.val]) = (d : ℚ_[q.val]) from Rat.cast_natCast d,
      Padic.eq_padicNorm] at hd
    change padicNorm q.val (d : ℚ) < ε
    exact_mod_cast hd
  obtain ⟨U,hu,good⟩ := bernardi_neighborhood loc near
  let _ : (U.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc U hu
  obtain ⟨n,hn,mem⟩ := common_local_multiple
    (A := fun _ : Unit => (W.map (Int.castRingHom ℚ)).Point) (fun _ => U.comap loc)
  refine ⟨n,hn,?_⟩
  rintro m ⟨k,rfl⟩ P
  apply good
  rw [mul_smul]
  exact mem () (k • P)

include origin in
theorem cm_point_den_small (S : Finset Nat.Primes) (ε : Nat.Primes → ℚ)
    (hε : ∀ q ∈ S, 0 < ε q) :
    ∃ n : ℕ, 0 < n ∧ ∀ m : ℕ, n ∣ m → ∀ P : (W.map (Int.castRingHom ℚ)).Point,
      m • P ≠ 0 → ∀ q ∈ S, padicNorm q.val (Nat.sqrt (bernardiX (m • P)).den : ℚ) < ε q := by
  choose n hn good using fun q : S => cm_point_den_small_one W origin q.val (ε q.val) (hε q.val q.property)
  refine ⟨∏ q : S, n q,Finset.prod_pos (fun q _ => hn q),?_⟩
  intro m hm P hP q hq
  exact good ⟨q,hq⟩ m (dvd_trans (Finset.dvd_prod_of_mem n (Finset.mem_univ _)) hm) P hP

end Q484.Signed
