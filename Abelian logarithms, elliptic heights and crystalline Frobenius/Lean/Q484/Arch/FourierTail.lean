import Q484.Arch.Uniform
import Q484.Arch.Shell

namespace Q484.Arch

open Filter

theorem retained_radius {d L : ℕ} {u : Fin d → ℤ} :
    u ∈ retainedModes d L ↔ shellRadius u ≤ L := by
  rw [retainedModes_mem]
  simp only [shellRadius, Finset.sup_le_iff, Finset.mem_univ, true_implies]
  exact forall_congr' fun i => by rw [abs_le]; omega

theorem retained_tendsto (d L : ℕ) (hl : 0 < L) :
    Tendsto (fun n : ℕ => retainedModes d (2 ^ n * L)) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (s.sup shellRadius)] with n hn
  intro u hu
  rw [retained_radius]
  exact (Finset.le_sup (f := shellRadius) hu).trans (hn.trans
    ((Nat.lt_two_pow_self (n := n)).le.trans (Nat.le_mul_of_pos_right _ hl)))

theorem retained_sum_split {d : ℕ} (L h : ℕ) (a : (Fin d → ℤ) → ℂ) :
    (∑ u ∈ retainedModes d (2 ^ (h + 1) * L), a u) =
    (∑ u ∈ retainedModes d (2 ^ h * L), a u) + ∑ u ∈ freqShell d L h, a u := by
  have he : retainedModes d (2 ^ (h + 1) * L) =
      retainedModes d (2 ^ h * L) ∪ freqShell d L h := by
    ext u
    simp only [Finset.mem_union, retained_radius, mem_freqShell, pow_succ, mul_assoc]
    have hle : 2 ^ h * L ≤ 2 ^ h * (2 * L) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  rw [he, Finset.sum_union]
  exact Finset.disjoint_left.mpr fun _ hu hv =>
    (not_lt_of_ge (retained_radius.mp hu)) (mem_freqShell.mp hv).1

theorem retained_error {d L H J B q : ℕ} {A C : ℝ}
    (hl : 0 < L) (ha : 0 ≤ A) (hc : 0 ≤ C) (cut : 8 * C ≤ L)
    (cost : (2 : ℝ) ^ H * (A * (2 * L)) ^ J * (4 * (L : ℝ) + 1) ^ d ≤ 2 ^ B)
    (hb : B ≤ q) (hd : J + d < q)
    (a : (Fin d → ℤ) → ℂ) {v : ℂ} (hs : HasSum a v)
    (hdec : ∀ h, ∀ u ∈ freqShell d L h,
      ‖a u‖ ≤ shellJet H J A u * (C / (shellRadius u : ℝ)) ^ q) :
    ‖v - ∑ u ∈ retainedModes d L, a u‖ ≤ (1 / 2 : ℝ) ^ q := by
  let b := fun h => ∑ u ∈ freqShell d L h,
    shellJet H J A u * (C / (shellRadius u : ℝ)) ^ q
  have ht := freqShell_tail d L H J B q ha hc cut cost hb hd
  have hn (h : ℕ) : 0 ≤ b h :=
    Finset.sum_nonneg fun u _ => by unfold shellJet; positivity
  let p := fun n : ℕ => ∑ u ∈ retainedModes d (2 ^ n * L), a u
  have htemp (n : ℕ) : ‖p n - p 0‖ ≤ ∑ h ∈ Finset.range n, b h := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have he : p (n + 1) = p n + ∑ u ∈ freqShell d L n, a u :=
        retained_sum_split L n a
      rw [he, add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add ih ((norm_sum_le _ _).trans
        (Finset.sum_le_sum (hdec n))))
  have hv : Tendsto (fun s : Finset (Fin d → ℤ) => ∑ u ∈ s, a u) atTop (nhds v) := hs
  have hp : Tendsto p atTop (nhds v) := hv.comp (retained_tendsto d L hl)
  have hlim : ‖v - p 0‖ ≤ (1 / 2 : ℝ) ^ q := by
    apply le_of_tendsto (hp.sub (tendsto_const_nhds (x := p 0))).norm
    exact Eventually.of_forall fun n => (htemp n).trans
      ((ht.1.sum_le_tsum _ (fun i _ => hn i)).trans ht.2)
  simpa only [p, pow_zero, one_mul] using hlim

end Q484.Arch
