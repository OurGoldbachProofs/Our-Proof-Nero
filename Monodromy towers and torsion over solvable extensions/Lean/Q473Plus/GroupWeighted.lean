import Q473Plus.Exact.CharacterFixed
import Q473Plus.RankedWeighted
namespace Q473Plus
open Exact Matrix Filter Topology
variable {p t : ℕ} [Fact p.Prime]
set_option maxHeartbeats 1200000
theorem group_spectrum_of_columns (H : Subgroup (Matrix.GeneralLinearGroup (Fin t) ℤ_[p])) [∀ h, Finite (characterFixed H h)]
    {S : Type} [Finite S]
    (A B U V : S → Matrix (Fin t) (Fin t) ℚ_[p])
    (ua : ∀ s, U s * A s = 1) (bv : ∀ s, B s * V s = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin t → ℤ)
    (r : Fin t → ℚ) (b : S → Fin t → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (columns : ∀ᶠ n in atTop, columnLattice
      (A (phase n) * diagonal (fun j => (p : ℚ_[p]) ^ e n j) * B (phase n)) =
      (integralCoinvariants H n).map integralInclusion) :
    ∃ (a : ℕ → Fin t → ℕ) (c : Fin t → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧
      (∀ n, Nonempty (characterFixed H n ≃+ (∀ j, ZMod (p ^ a n j)))) ∧
      (∀ j, Function.Periodic (c j) q) ∧
      ∀ᶠ n in atTop, ∀ j, (a n j : ℚ) = r j * 2^n + c j n := by
  choose v a ha hv hgroup using
    fun n => character_ordered H n
  have smith : ∀ᶠ n in atTop, smithPresentation
      (A (phase n) * diagonal (fun j => (p : ℚ_[p]) ^ e n j) * B (phase n))
      (fun j => (a n j : ℤ)) := by
    filter_upwards [columns] with n hn
    exact smithPresentation_of_basis _ _ (v n) (a n) (ha n) (hv n) hn
  choose c hc h using smithSpectrum A B U V ua bv phase hq cycle e
    (fun n j => (a n j : ℤ)) r b hr law smith
  refine ⟨a,c,ha,hgroup,hc,?_⟩
  filter_upwards [eventually_all.mpr h] with n he
  exact fun j => by simpa using he j


theorem group_spectrum_of_normalized_lattices (H : Subgroup (Matrix.GeneralLinearGroup (Fin t) ℤ_[p])) [∀ h, Finite (characterFixed H h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin t) (Fin t) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin t → ℤ)
    (r : Fin t → ℚ) (b : S → Fin t → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : S → Submodule ℤ_[p] (Fin t → ℚ_[p]))
    (norm : ∀ᶠ n in atTop,
      ((integralCoinvariants H n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p]) = L (phase n)) :
    ∃ (a : ℕ → Fin t → ℕ) (c : Fin t → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧
      (∀ n, Nonempty (characterFixed H n ≃+ (∀ j, ZMod (p ^ a n j)))) ∧
      (∀ j, Function.Periodic (c j) q) ∧
      ∀ᶠ n in atTop, ∀ j, (a n j : ℚ) = r j * 2^n + c j n := by
  classical
  let P := fun s => ∃ B V : Matrix (Fin t) (Fin t) ℚ_[p],
    B * V = 1 ∧ L s = columnLattice B
  have pick (s : S) : ∃ B V : Matrix (Fin t) (Fin t) ℚ_[p],
      B * V = 1 ∧ (P s → L s = columnLattice B) := by
    by_cases h : P s
    · obtain ⟨B,V,bv,hl⟩ := h
      exact ⟨B,V,bv,fun _ => hl⟩
    · exact ⟨1,1,one_mul _,fun hp => (h hp).elim⟩
  choose B V bv hc using pick
  refine group_spectrum_of_columns H (fun _ => A) B (fun _ => U) V
    (fun _ => ua) bv phase hq cycle e r b hr law ?_
  have h := phaseColumnForm phase A U (mul_eq_one_comm.mp ua) e
    (fun n => (integralCoinvariants H n).map integralInclusion) B
  apply Eventually.mono (h ?_) (fun n hn => hn.symm)
  filter_upwards [norm] with n hn
  refine hn.trans (hc (phase n) ?_)
  unfold P
  rw [← hn]
  exact columnBasis_normalized _ (character_rank H n)
    A U ua (fun j => -e n j)


def group_RankedSpectrum (H : Subgroup (Matrix.GeneralLinearGroup (Fin t) ℤ_[p])) (m : ℕ) : Prop :=
  ∃ (a : ℕ → Fin t → ℕ) (r : Fin t → ℚ)
    (b : Fin t → ℕ → ℚ) (q : ℕ), 0 < q ∧
    (∀ j, Function.Periodic (b j) q) ∧
    (∀ h, Monotone (a h)) ∧ (∀ j, 0 ≤ r j) ∧
    Fintype.card {j // 0 < r j} = m ∧
    ∀ᶠ h in atTop, Nonempty (characterFixed H h ≃+ (∀ j, ZMod (p ^ a h j))) ∧
      ∀ j, (a h j : ℚ) = r j * 2^h + b j h

theorem group_ranked_normalized (H : Subgroup (Matrix.GeneralLinearGroup (Fin t) ℤ_[p])) [∀ h, Finite (characterFixed H h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin t) (Fin t) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin t → ℤ)
    (r : Fin t → ℚ) (b : S → Fin t → ℚ)
    (hr : Monotone r) (pos : ∀ j, 0 ≤ r j)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : S → Submodule ℤ_[p] (Fin t → ℚ_[p]))
    (norm : ∀ᶠ n in atTop,
      ((integralCoinvariants H n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p]) = L (phase n)) :
    group_RankedSpectrum H (Fintype.card {j // 0 < r j}) := by
  obtain ⟨a,c,ha,hg,hc,he⟩ :=
    group_spectrum_of_normalized_lattices H A U ua phase hq cycle e r b hr law L norm
  unfold group_RankedSpectrum
  exact ⟨a,r,c,q,hq,hc,ha,pos,rfl,he.mono (fun n hn => ⟨hg n,hn⟩)⟩


theorem group_ranked_unsorted (H : Subgroup (Matrix.GeneralLinearGroup (Fin t) ℤ_[p])) [∀ h, Finite (characterFixed H h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin t) (Fin t) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin t → ℤ)
    (r : Fin t → ℚ) (b : S → Fin t → ℚ)
    (pos : ∀ j, 0 ≤ r j)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (L : S → Submodule ℤ_[p] (Fin t → ℚ_[p]))
    (norm : ∀ᶠ n in atTop,
      ((integralCoinvariants H n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p]) = L (phase n)) :
    group_RankedSpectrum H (Fintype.card {j // 0 < r j}) := by
  let σ := Tuple.sort r
  let f : (Fin t → ℚ_[p]) →ₗ[ℤ_[p]] (Fin t → ℚ_[p]) :=
    { toFun := fun x => x ∘ σ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inv : U.submatrix σ (Equiv.refl _) * A.submatrix (Equiv.refl _) σ = 1 := by
    rw [submatrix_mul_equiv, ua, submatrix_one_equiv]
  have card : Fintype.card {j // 0 < r j} = Fintype.card {j // 0 < (r ∘ σ) j} :=
    Fintype.card_congr (Equiv.subtypeEquiv σ (fun _ => Iff.rfl)).symm
  rw [card]
  apply group_ranked_normalized H _ _ inv phase hq cycle
    (fun n => e n ∘ σ) (r ∘ σ) (fun s => b s ∘ σ) (Tuple.monotone_sort r)
    (fun j => pos (σ j)) (law.mono fun _ hn j => hn (σ j)) (fun s => (L s).map f)
  filter_upwards [norm] with n hn
  conv_rhs => rw [← hn, ← Submodule.map_comp]
  congr 1
  apply LinearMap.ext
  intro x
  change (diagonal (fun j => (p : ℚ_[p]) ^ (-e n (σ j))) * U.submatrix σ (Equiv.refl _)) *ᵥ x =
    ((diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U) *ᵥ x) ∘ σ
  rw [← mulVec_mulVec, ← mulVec_mulVec, submatrix_mulVec_equiv]
  funext j
  simp [Matrix.mulVec_diagonal, Function.comp]

theorem group_ranked_weighted (H : Subgroup (Matrix.GeneralLinearGroup (Fin t) ℤ_[p])) [∀ h, Finite (characterFixed H h)]
    {S I J : Type} [Fintype S] [Fintype I] [DecidableEq I] [Fintype J]
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (pos : ∀ k, 0 ≤ ρ k) (per : ∀ k, Function.Periodic (β k) q)
    (depth : ∀ k, ∀ᶠ n in atTop, (D n k : ℚ) = ρ k * 2^n + β k n)
    (v : S → J → I → Fin t → ℚ_[p])
    (gen : ∀ᶠ n in atTop, (integralCoinvariants H n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ k, (p : ℚ_[p]) ^ D n k • v (u n) j k))
    (P : Module.End ℚ_[p] (Fin t → ℚ_[p])) (proj : ∀ x, P (P x) = P x)
    (eig : ∀ s j k, P (v s j k) = if 0 < ρ k then v s j k else 0)
    (full : Submodule.span ℚ_[p] (Set.range fun t : S × J × I => v t.1 t.2.1 t.2.2) = ⊤)
    (common : ∀ s t j k, isolate k (v t j k) ∈ Submodule.span ℚ_[p] (Set.range (v s))) :
    group_RankedSpectrum H (Module.finrank ℚ_[p] (LinearMap.range P)) := by
  classical
  obtain ⟨A,U,uaIdx,ua,card,supp,blocks⟩ := ranked_frame P proj v ρ eig full common
  let T := fun l => ({uaIdx l} : Finset I)
  have ht : ∀ l, (T l).Nonempty := fun l => Finset.singleton_nonempty _
  obtain ⟨c₀,hc₀⟩ := phase_rational U T v (by
    intro s l k hk
    obtain rfl := Finset.mem_singleton.mp hk
    exact blocks s l)
  obtain ⟨W,hw,inside⟩ := phase_inner U D T ht _ c₀ u v gen hc₀
  obtain ⟨phase,b,c,hp,hu,hd,hc⟩ := active_refinement u hq cycle D ρ β per depth T ht
  let e (n : ℕ) (j : Fin t) := (T j).inf' (ht j) (D n)
  let r (j : Fin t) := (T j).inf' (ht j) ρ
  let Z := fun j => Finset.univ.filter fun k => r j ≤ ρ k
  have inc : ∀ j, ∀ k ∈ Z j, r j ≤ ρ k := fun _ _ hk => (Finset.mem_filter.mp hk).2
  obtain ⟨F,hF⟩ := pair_stability U phase D e ρ r b c Z inc hd hc
    (fun n => (integralCoinvariants H n).map integralInclusion)
    (fun s => v s.1) (by simpa only [hu] using gen)
    (fun s j k l h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [r,T] using supp s.1 j k l h⟩)
    W hw inside
  have hrank : Fintype.card {j // 0 < r j} = Module.finrank ℚ_[p] (LinearMap.range P) := by
    refine Eq.trans (Fintype.card_congr (Equiv.subtypeEquiv (Equiv.refl _) ?_)) card
    intro j; simp [r,T]
  rw [← hrank]
  exact group_ranked_unsorted H A U ua phase hq hp e r c
    (fun j => Finset.le_inf' (ht j) _ (fun k _ => pos k)) hc F hF

end Q473Plus
