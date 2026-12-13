import SymSieveBoxDef
open Finset Filter
open scoped BigOperators
namespace SymPrime.Sieve
noncomputable section
open scoped Classical
theorem weight_ge {C : ℝ} (hc : 0 ≤ C) (d : ℕ) : 1 ≤ collision C d :=
  by
    unfold collision
    calc
      1 = ∏ _i ∈ d.primeFactors, (1 : ℝ) := by simp
      _ ≤ _ := by
        gcongr with i hi
        all_goals first | exact fun _ _ => zero_le_one | linarith [show 0 ≤ C / (↑i : ℝ) by positivity]

theorem pow_lin {C p : ℝ} (hc : 0 ≤ C) (hp : 1 ≤ p) (m : ℕ) :
    (1+C/p)^m ≤ 1+((1+C)^m-1)/p := by
  have hp' : 0 < p := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    refine le_trans (mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+C/p by positivity)) ?_
    have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr
      (one_le_pow₀ (show 1 ≤ 1+C by linarith) (n := m))) hc) (sub_nonneg.mpr hp)
    field_simp
    nlinarith

theorem weight_power {C : ℝ} (hc : 0 ≤ C) (d m : ℕ) :
    collision C d ^ m ≤ collision ((1+C)^m-1) d := by
  unfold collision
  rw [← Finset.prod_pow]
  gcongr with i hi
  exact pow_lin hc (by exact_mod_cast (Nat.mem_primeFactors.mp hi).1.one_lt.le) m

theorem weight_bound {C : ℝ} (hc : 0 ≤ C) {r : ℕ} (h : Fin r → ℕ) :
    boxWeight C h ≤ ∑ i : Fin (r+1), ∑ j : Fin (r+1),
      (if i < j then collision ((1+C)^((r+1)*(r+1))-1)
        ((Fin.cons 0 h : Fin (r+1) → ℕ) j - (Fin.cons 0 h : Fin (r+1) → ℕ) i)
       else 1) := by
  let f : Fin (r+1) → Fin (r+1) → ℝ := fun i j =>
    if i < j then collision C
      ((Fin.cons 0 h : Fin (r+1) → ℕ) j - (Fin.cons 0 h : Fin (r+1) → ℕ) i) else 1
  obtain ⟨⟨a,b⟩,_,ext⟩ := univ.exists_max_image (fun p : Fin (r+1) × Fin (r+1) => f p.1 p.2) univ_nonempty
  have le (i j) : f i j ≤ f a b := ext (i,j) (mem_univ _)
  have ge : 1 ≤ f a b := by simpa [f,lt_irrefl] using le a a
  apply le_trans (b := ∏ _i : Fin (r+1), f a b ^ (r+1))
  · unfold boxWeight
    gcongr with i hi
    · exact fun _ _ => Finset.prod_nonneg fun j _ => le_trans zero_le_one (weight_ge hc _)
    apply le_trans (b := ∏ _j ∈ Ioi i, f a b)
    · gcongr with j hj
      · exact fun _ _ => le_trans zero_le_one (weight_ge hc _)
      simpa only [f,if_pos (mem_Ioi.mp hj)] using le i j
    rw [prod_const]
    exact pow_le_pow_right₀ ge (by simpa using (card_le_univ (Ioi i)))
  rw [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  have pos : 0 ≤ (1+C)^((r+1)*(r+1))-1 := sub_nonneg.mpr (one_le_pow₀ (by linarith))
  refine le_trans ?_ (single_le_sum (f := _) (fun i _ => sum_nonneg fun j _ => ?_) (mem_univ a))
  · refine le_trans ?_ (single_le_sum (f := _) (fun j _ => ?_) (mem_univ b))
    · unfold f
      by_cases hb : a < b
      · simp only [if_pos hb]
        exact weight_power hc _ _
      · simp [hb]
    · split <;> first | exact le_trans zero_le_one (weight_ge pos _) | exact zero_le_one
  · split <;> first | exact le_trans zero_le_one (weight_ge pos _) | exact zero_le_one
theorem line_avg {r : ℕ} (B : Fin r → Finset ℕ) (j : Fin r) (f : (Fin r → ℕ) → ℝ)
    (K : ℝ) (bound : ∀ h, h ∈ Fintype.piFinset B →
      ∑ x ∈ B j, f (Function.update h j x) ≤ K) :
    (#(B j) : ℝ) * (∑ h ∈ Fintype.piFinset B, f h) ≤
      (#(Fintype.piFinset B) : ℝ) * K := by
  let P := Fintype.piFinset B
  let swap : (Fin r → ℕ) × ℕ → (Fin r → ℕ) × ℕ := fun p => (Function.update p.1 j p.2,p.1 j)
  have mem : ∀ p ∈ P ×ˢ (B j), swap p ∈ P ×ˢ (B j) := by
    rintro ⟨h,x⟩ hp
    obtain ⟨hh,hx⟩ := mem_product.mp hp
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,Fintype.mem_piFinset.mp hh j⟩
    intro i
    by_cases he : i = j
    · subst i; simpa [swap] using hx
    · simpa [swap,he] using Fintype.mem_piFinset.mp hh i
  have inv : Function.Involutive swap := by
    rintro ⟨h,x⟩
    simp [swap]
  have eq : ∑ p ∈ P ×ˢ B j, f p.1 = ∑ p ∈ P ×ˢ B j, f (Function.update p.1 j p.2) := by
    symm
    exact sum_bij (fun p _ => swap p) mem (fun _ _ _ _ h => inv.injective h)
      (fun p hp => ⟨swap p,mem p hp,inv p⟩) (fun _ _ => rfl)
  rw [sum_product, sum_product] at eq
  simp only [sum_const,nsmul_eq_mul, ← Finset.mul_sum] at eq
  rw [eq]
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul P _ K bound

theorem shift_avg {C K E : ℝ} (hc : 0 ≤ C) (hk : 0 ≤ K)
    {X : ℕ} (h : ∀ a b : ℕ, b ≤ X → ∑ d ∈ Ico a b, collision C d ≤ K*((b-a:ℕ):ℝ)+E)
    (y a b : ℕ) (hb : b ≤ X) :
    ∑ x ∈ Ico a b, collision C (x-y) ≤ (K+1)*((b-a : ℕ):ℝ)+E := by
  let S := (Ico a b).filter (fun x => y ≤ x)
  have sub : S.image (fun x => x-y) ⊆ Ico (a-y) (b-y) := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
    simp only [S,mem_filter,mem_Ico] at hx
    rw [mem_Ico]; omega
  have inj : Set.InjOn (fun x => x-y) (S : Set ℕ) := by
    intro x hx z hz he
    simp only [S,mem_coe,mem_filter] at hx hz
    dsimp at he; omega
  have bound : (∑ x ∈ S, collision C (x-y)) ≤ K*((b-a:ℕ):ℝ)+E := by
    rw [← sum_image inj]
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => le_trans zero_le_one (weight_ge hc _))
    apply le_trans (h _ _ (by omega))
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by exact_mod_cast (show b-y-(a-y) ≤ b-a by omega)) hk) _
  have s : ∀ x ∈ Ico a b, collision C (x-y) ≤ (if y ≤ x then collision C (x-y) else 0) + 1 := by
    intro x _
    split
    · linarith
    · simp [Nat.sub_eq_zero_of_le (show x ≤ y by omega),collision]
  apply le_trans (sum_le_sum s)
  rw [sum_add_distrib, ← sum_filter, sum_const, nsmul_eq_mul, Nat.card_Ico]
  unfold S at bound
  linarith

