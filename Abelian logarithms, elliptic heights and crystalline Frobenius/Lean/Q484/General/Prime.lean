import Q484.Main.PrimeStability

namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Readout Filter Finset
open scoped Classical

variable {κ : Type} [Fintype κ]

private theorem matrix_bound (A : Matrix κ κ ℤ) :
    ∃ M : ℕ, ∀ i j, |A i j| ≤ (M : ℤ) := by
  refine ⟨∑ x, ∑ y, (A x y).natAbs, fun i j => ?_⟩
  have h : (A i j).natAbs ≤ ∑ x, ∑ y, (A x y).natAbs := by
    exact (Finset.single_le_sum (f := fun y => (A i y).natAbs) (by intros; omega)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun x => ∑ y, (A x y).natAbs)
        (by intros; omega) (Finset.mem_univ i))
  rw [← Int.natCast_natAbs]
  exact_mod_cast h


/-- Each fixed integral matrix realized projectively in every prime window
eventually preserves the complex solution space. -/
theorem prime_stable (F : ℕ → Set (κ → ℤ)) (L : Matrix κ κ ℤ)
    {b d : ℕ} (hd : d = Fintype.card κ)
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    (hrows : ∀ᶠ r in atTop, ∀ f ∈ F r, ∀ i, (f i).natAbs ≤ 2^prevBits b r (j r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (κ → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val))),
      (∀ᶠ r in atTop, ∀ p : ↥(P r), ∃ (g : G r) (c : ZMod p.val),
        ∀ z : κ → ZMod p.val,
          (L.map (Int.castRingHom (ZMod p.val))).mulVec z = c • ρ r p g z) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-a)) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r),
        (L.map (Int.castRingHom ℂ)).mulVec z ∈ equationSpace ℂ (F r) := by
  intro P W B _ h ρ hρ upper
  let C := fun r => ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p
  let E := fun r => complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r))
  let s := fun r => (univ : Finset (G r))
  let u := fun r => (univ : Finset (C r))
  let D := fun r => (degree b r (j r) : ℝ)
  have hD : Tendsto D atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (degree_top_stages hb hj)
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hu := moving_ceil_upper s u E D hD (A := A) (show (0:ℝ) < 1 by norm_num) ha'
    (Eventually.of_forall (fun _ => univ_nonempty)) (by
      filter_upwards [upper] with r hr
      exact ⟨univ_nonempty, fun z _ => hr z⟩)
  have hc : 0 < Real.log 2 / 20 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hc1 : Real.log 2 / 20 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  obtain ⟨M,hM⟩ := matrix_bound L
  let T := (L.map (Int.castRingHom ℂ)).mulVecLin
  have hT : ∀ v : κ → ℤ, T (fun i => (v i : ℂ)) = fun i => (L.mulVec v i : ℂ) := by
    intro v
    funext i
    change (∑ j, (Int.castRingHom ℂ) (L i j) * (v j : ℂ)) =
      ((∑ j, L i j * v j : ℤ) : ℂ)
    simp only [Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
  filter_upwards [moving_parameters hb hc hc1 ha hj, eventually_ge_atTop (d*d*M),
    eventually_ge_atTop (d.factorial*d+d+1), primeWindow_supply hb hj, hρ, hrows, hu]
    with r hpar hdm hr hp hact hrow hup
  intro z hz
  by_contra hn
  let t := Q484.Scales.count b r (j r)
  obtain ⟨l,x,hl,h0,h1,hx,hbudget⟩ := hpar (P r).card hp.1 hp.2
  have hr1 : 1 ≤ r := by omega
  have ht : 0 < t := pow_pos hr1 _
  have hpt : 16*t ≤ (P r).card := hp.2
  have htest := prime_tests_scaled (G := G r) (c := 1) (a := a) (D := D r)
    (F r) L T hT ⟨z,hz,hn⟩ (2^prevBits b r (j r)) M (3*t) hrow hM
    (by
      intro i m him
      rw [← hd] at him ⊢
      exact movement_size hb hr hdm him)
    (P r) (by omega) (card_pos.mp (by omega)) (B r) (h r) (ρ r) hact hl
    (by
      intro p hmem
      have hprime : p.Prime := (primeWindow_mem hmem).2.2
      apply one_div_le_one_div_of_le (by exact_mod_cast hprime.pos)
      exact_mod_cast (primeWindow_mem hmem).2.1)
    h0 h1 hx (by simpa only [one_mul] using hbudget)
  obtain ⟨q,hq,hm,he⟩ := htest
  obtain ⟨e,he',hcount⟩ := common_complement_count (s r) q (u r)
    (successThreshold 1 a (D r) (u r).card) (movesAt (W r) (ρ r)) (E r)
    hq hup.1 hm (by simpa only [s,u,E,D,C,card_univ] using he)
  exact (hup.2 e he').not_ge hcount

end Q484.General
