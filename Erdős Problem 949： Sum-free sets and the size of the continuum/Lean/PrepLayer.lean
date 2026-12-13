/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Modified from Xiang LevyProduct, NormalMeasure and Prikry
import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]
lemma cardLeM_imageM {f : M → M} (hf : DefFn1 M f) {X S : M}
    (hS : ∀ y : M, y ∈ₘ S ↔ ∃ x : M, x ∈ₘ X ∧ f x = y) :
    CardLeM S X :=
  cardLeM_of_surj (isFuncM_mkFuncM hf fun x hx => (hS _).mpr ⟨x, hx, rfl⟩) fun y hy => by
    rcases (hS y).mp hy with ⟨x, hx, rfl⟩
    exact ⟨x, hx, appM_mkFuncM hf (fun x' hx' => (hS _).mpr ⟨x', hx', rfl⟩) hx⟩
lemma isFuncM_to_ranM {f X Y : M} (hf : IsFuncM f X Y) : IsFuncM f X (ranM f) := by
  refine ⟨fun z hz => ?_, fun a ha => ?_⟩
  · rcases mem_prodM.mp (hf.1 z hz) with ⟨a, ha, b, _, rfl⟩
    exact mem_prodM.mpr ⟨a, ha, b, mem_ranM.mpr ⟨a, hz⟩, rfl⟩
  · obtain ⟨b, _, hmem, huniq⟩ := hf.2 a ha
    exact ⟨b, mem_ranM.mpr ⟨a, hmem⟩, hmem, huniq⟩
lemma defFn1_cardM : DefFn1 M (cardM (M := M)) :=
  ((Def2.of_def1_right def1_isCardinalM).and def2_cardEqM.swap).iff_of_equiv fun X _κ =>
    ⟨fun ⟨hκ, hEq⟩ => (cardEqM_iff_eq (cardM_isCardinal X) hκ).mp
        (cardEqM_trans (cardM_cardEq X) (cardEqM_symm hEq)),
     fun h => h ▸ ⟨cardM_isCardinal X, cardM_cardEq X⟩⟩
lemma cardLtM_of_le_cardLtM {κ X Y : M} (hκ : IsInfCardinalM κ)
    (hXY : CardLeM X Y) (hY : CardLtM Y κ) : CardLtM X κ := by
  have hc_le : cardM X ⊆ₘ cardM Y := cardM_le_iff.mpr hXY
  have hY_lt : cardM Y ∈ₘ κ := by
    rw [← cardM_eq_self hκ.1]; exact cardM_lt_iff.mpr hY
  have hc_lt : cardM X ∈ₘ κ := by
    rcases (ord_sub_iff (cardM_isCardinal X).1 (cardM_isCardinal Y).1).mp hc_le with hlt | heq
    · exact hκ.1.1.1 _ hY_lt _ hlt
    · exact heq ▸ hY_lt
  exact cardM_lt_iff.mp (by rw [cardM_eq_self hκ.1]; exact hc_lt)
lemma cardLtM_of_mem_cardinal {κ γ : M} (hκ : IsInfCardinalM κ) (hγ : γ ∈ₘ κ) :
    CardLtM γ κ := by
  have hle : cardM γ ⊆ₘ γ := cardM_sub_ord (isOrdinalM_mem hκ.1.1 hγ)
  have hlt : cardM γ ∈ₘ κ := by
    rcases (ord_sub_iff (cardM_isCardinal γ).1 (isOrdinalM_mem hκ.1.1 hγ)).mp hle with h | h
    · exact hκ.1.1.1 γ hγ _ h
    · rw [h]; exact hγ
  exact cardM_lt_iff.mp (by rw [cardM_eq_self hκ.1]; exact hlt)
lemma def1_of_def2_fst_snd {R : M → M → Prop} (hR : Def2 M R) :
    Def1 M (fun p => R (fstM p) (sndM p)) := by
  have h3 : Definable M (fun xs : Fin 3 → M => (fstM (xs 0) = xs 1 ∧ sndM (xs 0) = xs 2) ∧ R (xs 1) (xs 2)) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 1]) defFn1_fstM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2]) defFn1_sndM))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) hR))
  have h2 := (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact (Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc]
/-- A union of `< μ` sets each of size `< μ` has size `< μ` when `μ` is a regular cardinal. -/
lemma cardLtM_sUnion_of_regular {μ I : M} (hμ : IsRegularCardM μ)
    (hI : CardLtM I μ) (hmem : ∀ X : M, X ∈ₘ I → CardLtM X μ) :
    CardLtM (sUnionM I) μ := by
  have hI_lt : cardM I ∈ₘ μ := by rw [← cardM_eq_self hμ.1.1]; exact cardM_lt_iff.mpr hI
  obtain ⟨eI, heI⟩ := cardM_cardEq I
  -- `i ↦ cardM (eI ⬝ₘ i)` maps `cardM I → μ`, so by regularity of `μ` it is bounded by some `δ ∈ₘ μ`!
  let cFn : M → M := fun i => cardM (eI ⬝ₘ i)
  have hcFn_def : DefFn1 M cFn := DefFn1.comp (DefFn2.fix_left defFn2_appM eI) defFn1_cardM
  have hcFn_lt : ∀ i : M, i ∈ₘ cardM I → cFn i ∈ₘ μ := fun i hi => by
    rw [← cardM_eq_self hμ.1.1]; exact cardM_lt_iff.mpr (hmem _ (appM_mem heI.1.1 hi))
  obtain ⟨δ, hδμ, hδbd⟩ := hμ.2 (cardM I) (mkFuncM (cardM I) hcFn_def) hI_lt (isFuncM_mkFuncM hcFn_def hcFn_lt)
  -- Take `θ := max(cardM I, δ, ωₘ) < μ` if `ωₘ < μ`, or handle `μ = ωₘ` directly!
  by_cases hωμ : omegaM M ∈ₘ μ
  · -- Pick an infinite cardinal `θ ∈ₘ μ` with `cardM I ⊆ₘ θ` and `δ ⊆ₘ θ`:
    -- Specifically `θ := succCardM (cardM (cardM I ∪ₘ δ ∪ₘ omegaM M))`? No, `μ` might not be a limit cardinal (`μ` is only regular)!
    -- Simply take `θ := max(cardM I, cardM δ, omegaM M)`!
    have hδ_lt : cardM δ ∈ₘ μ := by
      have hsub : cardM δ ⊆ₘ δ := cardM_sub_ord (isOrdinalM_mem hμ.1.1.1 hδμ)
      rcases (ord_sub_iff (cardM_isCardinal δ).1 (isOrdinalM_mem hμ.1.1.1 hδμ)).mp hsub with h | h
      · exact hμ.1.1.1.1 δ hδμ _ h
      · rw [h]; exact hδμ
    have hex_θ : ∃ θ : M, IsInfCardinalM θ ∧ θ ∈ₘ μ ∧ CardLeM I θ ∧ ∀ X : M, X ∈ₘ I → CardLeM X θ := by
      have h1 : CardLeM I (cardM I) := cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq I))
      have h2 : ∀ X : M, X ∈ₘ I → CardLeM X δ := fun X hX => by
        obtain ⟨i, hi, heq⟩ := heI.2 X hX
        have hlt : cardM X ∈ₘ δ := by
          have h := hδbd i hi
          rw [appM_mkFuncM hcFn_def hcFn_lt hi] at h
          dsimp only [cFn] at h; rwa [heq] at h
        exact cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq X)))
          (cardLeM_of_subM ((isOrdinalM_mem hμ.1.1.1 hδμ).1 _ hlt))
      have h2' : ∀ X : M, X ∈ₘ I → CardLeM X (cardM δ) := fun X hX =>
        cardLeM_trans (h2 X hX) (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq δ)))
      have hIord := (cardM_isCardinal I).1
      have hδord := (cardM_isCardinal δ).1
      by_cases hIδ : cardM I ⊆ₘ cardM δ
      · by_cases hδω : cardM δ ⊆ₘ omegaM M
        · exact ⟨omegaM M, ⟨omegaM_isCardinal, subM_refl _⟩, hωμ,
            cardLeM_trans h1 (cardLeM_of_subM (subM_trans hIδ hδω)),
            fun X hX => cardLeM_trans (h2' X hX) (cardLeM_of_subM hδω)⟩
        · have hωδ : omegaM M ⊆ₘ cardM δ := by
            rcases ord_trichotomy omegaM_isOrdinal hδord with h | h | h
            · exact hδord.1 _ h
            · rw [h]; exact subM_refl _
            · exact (hδω (omegaM_isOrdinal.1 _ h)).elim
          exact ⟨cardM δ, ⟨cardM_isCardinal δ, hωδ⟩, hδ_lt,
            cardLeM_trans h1 (cardLeM_of_subM hIδ), h2'⟩
      · have hδI : cardM δ ⊆ₘ cardM I := by
          rcases ord_trichotomy hIord hδord with h | h | h
          · exact (hIδ (hδord.1 _ h)).elim
          · rw [h]; exact subM_refl _
          · exact hIord.1 _ h
        by_cases hIω : cardM I ⊆ₘ omegaM M
        · exact ⟨omegaM M, ⟨omegaM_isCardinal, subM_refl _⟩, hωμ,
            cardLeM_trans h1 (cardLeM_of_subM hIω),
            fun X hX => cardLeM_trans (h2' X hX) (cardLeM_of_subM (subM_trans hδI hIω))⟩
        · have hωI : omegaM M ⊆ₘ cardM I := by
            rcases ord_trichotomy omegaM_isOrdinal hIord with h | h | h
            · exact hIord.1 _ h
            · rw [h]; exact subM_refl _
            · exact (hIω (omegaM_isOrdinal.1 _ h)).elim
          exact ⟨cardM I, ⟨cardM_isCardinal I, hωI⟩, hI_lt, h1,
            fun X hX => cardLeM_trans (h2' X hX) (cardLeM_of_subM hδI)⟩
    obtain ⟨θ, hθinf, hθμ, hIθ, hXθ⟩ := hex_θ
    exact cardLtM_of_le_cardLtM hμ.1 (cardLeM_sUnion hθinf hIθ hXθ) (cardLtM_of_mem_cardinal hμ.1 hθμ)
  · -- Case `μ = omegaM M`: `I` is finite and every `X ∈ₘ I` is finite, so `sUnionM I` is finite!
    have hμeq : μ = omegaM M := by
      rcases ord_trichotomy omegaM_isOrdinal hμ.1.1.1 with h | h | h
      · exact (hωμ h).elim
      · exact h.symm
      · exact (mem_irreflM _ (hμ.1.2 μ h)).elim
    subst hμeq
    have hIfin : IsFiniteM I := isFiniteM_iff_cardM_mem_omegaM.mpr hI_lt
    have hXfin : ∀ X : M, X ∈ₘ I → IsFiniteM X := fun X hX =>
      isFiniteM_iff_cardM_mem_omegaM.mpr (by rw [← cardM_eq_self omegaM_isCardinal]; exact cardM_lt_iff.mpr (hmem X hX))
    exact cardM_lt_iff.mp (by rw [cardM_eq_self omegaM_isCardinal]; exact isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_sUnion_fin hIfin hXfin))

def IsLayerCond (lam μ D p : M) : Prop :=
  IsFuncM p (domM p) μ ∧ domM p ⊆ₘ D ∧ CardLtM (domM p) lam
lemma def1_isLayerCond (lam μ D : M) : Def1 M (IsLayerCond lam μ D) := by
  have h1 : Def1 M (fun p => IsFuncM p (domM p) μ) := by
    have h2 : Definable M (fun xs : Fin 2 → M => domM (xs 0) = xs 1 ∧ IsFuncM (xs 0) (xs 1) μ) :=
      defFn1_domM.and (Def2.of_def3_third μ def3_isFuncM)
    exact (Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc]
  have h2 : Def1 M (fun p => domM p ⊆ₘ D) :=
    Def1.comp_fn defFn1_domM (Def1.of_def2_right D def2_subM)
  have h3 : Def1 M (fun p => CardLtM (domM p) lam) :=
    Def1.comp_fn defFn1_domM (Def1.of_def2_right lam def2_cardLtM)
  exact h1.and (h2.and h3)
noncomputable def layerPoset {lam μ D : M} (hlam : IsInfCardinalM lam) : ForcingPoset M where
  P := sepM (powersetM (D ×ₘ μ)) (def1_isLayerCond lam μ D)
  le := sepM ((sepM (powersetM (D ×ₘ μ)) (def1_isLayerCond lam μ D)) ×ₘ
              (sepM (powersetM (D ×ₘ μ)) (def1_isLayerCond lam μ D)))
    (def1_of_def2_fst_snd def2_subM.swap)
  one := emptyM M
  le_sub := sepM_sub _
  one_mem := by
    rw [mem_sepM, mem_powersetM]
    have hdom0 : domM (emptyM M) = emptyM M := eq_emptyM_iff.mpr fun a ha => by
      rcases mem_domM.mp ha with ⟨b, hb⟩; exact notMem_emptyM _ hb
    refine ⟨fun _ h => (notMem_emptyM _ h).elim, ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim⟩,
      fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim, ?_⟩
    rw [hdom0]
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1, cardM_eq_self (omegaM_mem_isCardinal mem_omegaM_zero)]; exact hlam.2 _ mem_omegaM_zero)
  refl := fun p hp => by
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, p, hp, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact subM_refl p⟩
  trans := fun p q r hpq hqr => by
    obtain ⟨hpq_p, h1⟩ := (mem_sepM _).mp hpq
    obtain ⟨hqr_p, h2⟩ := (mem_sepM _).mp hqr
    rw [fstM_opairM, sndM_opairM] at h1 h2
    have hp : p ∈ₘ sepM (powersetM (D ×ₘ μ)) (def1_isLayerCond lam μ D) := by
      rcases mem_prodM.mp hpq_p with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hr : r ∈ₘ sepM (powersetM (D ×ₘ μ)) (def1_isLayerCond lam μ D) := by
      rcases mem_prodM.mp hqr_p with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, r, hr, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact subM_trans h2 h1⟩
  le_one := fun p hp => by
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨p, hp, emptyM M, ?_, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact fun _ h => (notMem_emptyM _ h).elim⟩
    rw [mem_sepM, mem_powersetM]
    have hdom0 : domM (emptyM M) = emptyM M := eq_emptyM_iff.mpr fun a ha => by
      rcases mem_domM.mp ha with ⟨b, hb⟩; exact notMem_emptyM _ hb
    refine ⟨fun _ h => (notMem_emptyM _ h).elim, ⟨fun _ h => (notMem_emptyM _ h).elim, fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim⟩,
      fun _ h => (notMem_emptyM _ (hdom0 ▸ h)).elim, ?_⟩
    rw [hdom0]
    exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1, cardM_eq_self (omegaM_mem_isCardinal mem_omegaM_zero)]; exact hlam.2 _ mem_omegaM_zero)

lemma mem_layerPoset_iff {lam μ D p : M} (hlam : IsInfCardinalM lam) :
    p ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P ↔ IsLayerCond lam μ D p := by
  dsimp only [layerPoset]; rw [mem_sepM, mem_powersetM]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  intro z hz
  rcases mem_prodM.mp (h.1.1 z hz) with ⟨a, ha, b, hb, rfl⟩
  exact mem_prodM.mpr ⟨a, h.2.1 a ha, b, hb, rfl⟩

lemma ple_layerPoset_iff {lam μ D q p : M} (hlam : IsInfCardinalM lam)
    (hq : q ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P) (hp : p ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P) :
    ple (layerPoset (μ := μ) (D := D) hlam) q p ↔ p ⊆ₘ q := by
  dsimp only [ple, layerPoset]; rw [mem_sepM]
  refine ⟨fun h => ?_, fun h => ⟨mem_prodM.mpr ⟨q, hq, p, hp, rfl⟩, ?_⟩⟩
  · have h' := h.2; rwa [fstM_opairM, sndM_opairM] at h'
  · rwa [fstM_opairM, sndM_opairM]

theorem layer_isClosed {lam μ D : M} (hlam : IsRegularCardM lam) :
    IsKappaClosedM (layerPoset (μ := μ) (D := D) hlam.1) lam := by
  let ℙ := layerPoset (μ := μ) (D := D) hlam.1
  refine ⟨hlam.1, fun γ f hγord hγ hf hdec => ?_⟩
  let q := sUnionM (ranM f)
  have hfi_cond : ∀ i : M, i ∈ₘ γ → IsLayerCond lam μ D (f ⬝ₘ i) := fun i hi =>
    (mem_layerPoset_iff hlam.1).mp (appM_mem hf hi)
  have hfi_sub_q : ∀ i : M, i ∈ₘ γ → (f ⬝ₘ i) ⊆ₘ q := fun i hi z hz =>
    mem_sUnionM.mpr ⟨f ⬝ₘ i, mem_ranM.mpr ⟨i, opairM_appM_mem hf hi⟩, hz⟩
  have hq_dom_eq : domM q = sUnionM (imageM (ranM f) defFn1_domM) := by
    apply extM; intro a
    rw [mem_domM, mem_sUnionM]
    constructor
    · rintro ⟨b, hb⟩
      rcases mem_sUnionM.mp hb with ⟨p, hp, hbp⟩
      exact ⟨domM p, (mem_imageM defFn1_domM).mpr ⟨p, hp, rfl⟩, mem_domM.mpr ⟨b, hbp⟩⟩
    · rintro ⟨D, hD, haD⟩
      rcases (mem_imageM defFn1_domM).mp hD with ⟨p, hp, rfl⟩
      rcases mem_domM.mp haD with ⟨b, hbp⟩
      exact ⟨b, mem_sUnionM.mpr ⟨p, hp, hbp⟩⟩
  have hq_mem : q ∈ₘ ℙ.P := by
    rw [mem_layerPoset_iff hlam.1]
    have hq_fn : IsFuncM q (domM q) μ := by
      refine ⟨fun z hz => ?_, fun a ha => ?_⟩
      · rcases mem_sUnionM.mp hz with ⟨p, hp, hzp⟩
        rcases mem_ranM.mp hp with ⟨i, hi⟩
        have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
        have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
        rcases mem_prodM.mp ((hfi_cond i hiγ).1.1 z (hpeq.symm ▸ hzp)) with ⟨a, _, b, hbμ, rfl⟩
        exact mem_prodM.mpr ⟨a, mem_domM.mpr ⟨b, hz⟩, b, hbμ, rfl⟩
      · rcases mem_domM.mp ha with ⟨b, hab⟩
        rcases mem_sUnionM.mp hab with ⟨p, hp, habp⟩
        rcases mem_ranM.mp hp with ⟨i, hi⟩
        have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
        have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
        have hbμ : b ∈ₘ μ := by
          rcases mem_prodM.mp ((hfi_cond i hiγ).1.1 _ (hpeq.symm ▸ habp)) with ⟨_, _, b', hb', heq⟩
          exact (opairM_inj heq).2 ▸ hb'
        refine ⟨b, hbμ, hab, fun b' hab' => ?_⟩
        rcases mem_sUnionM.mp hab' with ⟨p', hp', hab'p'⟩
        rcases mem_ranM.mp hp' with ⟨j, hj⟩
        have hjγ : j ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hj) with ⟨j', hj', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hj'
        have hp'eq : (f ⬝ₘ j) = p' := appM_eq_of_mem hf hj
        have h1 : opairM a b ∈ₘ (f ⬝ₘ i) := hpeq ▸ habp
        have h2 : opairM a b' ∈ₘ (f ⬝ₘ j) := hp'eq ▸ hab'p'
        rcases ord_trichotomy (isOrdinalM_mem hγord hiγ) (isOrdinalM_mem hγord hjγ) with hij | rfl | hji
        · have hsub : (f ⬝ₘ i) ⊆ₘ (f ⬝ₘ j) := (ple_layerPoset_iff hlam.1 (appM_mem hf hjγ) (appM_mem hf hiγ)).mp (hdec i j hiγ hjγ hij)
          have hb_eq := appM_eq_of_mem (hfi_cond j hjγ).1 (hsub _ h1)
          exact (appM_eq_of_mem (hfi_cond j hjγ).1 h2).symm.trans hb_eq
        · exact (appM_eq_of_mem (hfi_cond i hiγ).1 h2).symm.trans (appM_eq_of_mem (hfi_cond i hiγ).1 h1)
        · have hsub : (f ⬝ₘ j) ⊆ₘ (f ⬝ₘ i) := (ple_layerPoset_iff hlam.1 (appM_mem hf hiγ) (appM_mem hf hjγ)).mp (hdec j i hjγ hiγ hji)
          exact (appM_eq_of_mem (hfi_cond i hiγ).1 (hsub _ h2)).symm.trans (appM_eq_of_mem (hfi_cond i hiγ).1 h1)
    refine ⟨hq_fn, fun a ha => ?_, ?_⟩
    · rcases mem_domM.mp ha with ⟨b, hab⟩
      rcases mem_sUnionM.mp hab with ⟨p, hp, habp⟩
      rcases mem_ranM.mp hp with ⟨i, hi⟩
      have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
      have hpeq : (f ⬝ₘ i) = p := appM_eq_of_mem hf hi
      exact (hfi_cond i hiγ).2.1 a (mem_domM.mpr ⟨b, hpeq ▸ habp⟩)
    · rw [hq_dom_eq]
      have hran_le : CardLeM (ranM f) γ :=
        cardLeM_of_surj (isFuncM_to_ranM hf) fun p hp => by
          rcases mem_ranM.mp hp with ⟨i, hi⟩
          have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
          exact ⟨i, hiγ, appM_eq_of_mem (isFuncM_to_ranM hf) hi⟩
      have hI_lt : CardLtM (imageM (ranM f) defFn1_domM) lam :=
        cardLtM_of_le_cardLtM hlam.1
          (cardLeM_trans (cardLeM_imageM defFn1_domM fun _ => mem_imageM defFn1_domM) hran_le)
          (cardLtM_of_mem_cardinal hlam.1 hγ)
      refine cardLtM_sUnion_of_regular hlam hI_lt fun D hD => ?_
      rcases (mem_imageM defFn1_domM).mp hD with ⟨p, hp, rfl⟩
      rcases mem_ranM.mp hp with ⟨i, hi⟩
      have hiγ : i ∈ₘ γ := by rcases mem_prodM.mp (hf.1 _ hi) with ⟨i', hi', _, _, heq⟩; exact (opairM_inj heq).1 ▸ hi'
      rw [← appM_eq_of_mem hf hi]; exact (hfi_cond i hiγ).2.2
  exact ⟨q, hq_mem, fun i hi => (ple_layerPoset_iff hlam.1 hq_mem (appM_mem hf hi)).mpr (hfi_sub_q i hi)⟩

lemma layer_union_compat {lam μ D p₁ p₂ : M} (hlam : IsInfCardinalM lam)
    (hp₁ : p₁ ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P) (hp₂ : p₂ ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P)
    (hagr : ∀ a : M, a ∈ₘ domM p₁ → a ∈ₘ domM p₂ → (p₁ ⬝ₘ a) = (p₂ ⬝ₘ a)) :
    (p₁ ∪ₘ p₂) ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P ∧
      ple (layerPoset (μ := μ) (D := D) hlam) (p₁ ∪ₘ p₂) p₁ ∧
      ple (layerPoset (μ := μ) (D := D) hlam) (p₁ ∪ₘ p₂) p₂ := by
  have hc₁ := (mem_layerPoset_iff hlam).mp hp₁
  have hc₂ := (mem_layerPoset_iff hlam).mp hp₂
  have hdom_eq : domM (p₁ ∪ₘ p₂) = (domM p₁ ∪ₘ domM p₂) := extM fun a => by
    rw [mem_domM, mem_unionM, mem_domM, mem_domM]
    exact ⟨fun ⟨b, hb⟩ => (mem_unionM.mp hb).elim (fun h => Or.inl ⟨b, h⟩) (fun h => Or.inr ⟨b, h⟩),
           fun h => h.elim (fun ⟨b, hb⟩ => ⟨b, mem_unionM.mpr (Or.inl hb)⟩) (fun ⟨b, hb⟩ => ⟨b, mem_unionM.mpr (Or.inr hb)⟩)⟩
  have hfn : IsFuncM (p₁ ∪ₘ p₂) (domM (p₁ ∪ₘ p₂)) μ := by
    refine ⟨fun z hz => ?_, fun a ha => ?_⟩
    · rcases mem_unionM.mp hz with h1 | h2
      · rcases mem_prodM.mp (hc₁.1.1 z h1) with ⟨a, ha, b, hb, rfl⟩
        exact mem_prodM.mpr ⟨a, hdom_eq.symm ▸ mem_unionM.mpr (Or.inl ha), b, hb, rfl⟩
      · rcases mem_prodM.mp (hc₂.1.1 z h2) with ⟨a, ha, b, hb, rfl⟩
        exact mem_prodM.mpr ⟨a, hdom_eq.symm ▸ mem_unionM.mpr (Or.inr ha), b, hb, rfl⟩
    · rcases mem_unionM.mp (hdom_eq ▸ ha) with ha1 | ha2
      · obtain ⟨b, hbμ, hmem, huniq⟩ := hc₁.1.2 a ha1
        refine ⟨b, hbμ, mem_unionM.mpr (Or.inl hmem), fun b' hb' => ?_⟩
        rcases mem_unionM.mp hb' with h1 | h2
        · exact huniq b' h1
        · have hb'_eq := appM_eq_of_mem hc₂.1 h2
          have hb_eq := appM_eq_of_mem hc₁.1 hmem
          exact hb'_eq.symm.trans ((hagr a ha1 (mem_domM.mpr ⟨b', h2⟩)).symm.trans hb_eq)
      · obtain ⟨b, hbμ, hmem, huniq⟩ := hc₂.1.2 a ha2
        refine ⟨b, hbμ, mem_unionM.mpr (Or.inr hmem), fun b' hb' => ?_⟩
        rcases mem_unionM.mp hb' with h1 | h2
        · have hb'_eq := appM_eq_of_mem hc₁.1 h1
          have hb_eq := appM_eq_of_mem hc₂.1 hmem
          exact hb'_eq.symm.trans ((hagr a (mem_domM.mpr ⟨b', h1⟩) ha2).trans hb_eq)
        · exact huniq b' h2
  have hmem : (p₁ ∪ₘ p₂) ∈ₘ (layerPoset (μ := μ) (D := D) hlam).P := by
    rw [mem_layerPoset_iff hlam]
    refine ⟨hfn, fun a ha => (mem_unionM.mp (hdom_eq ▸ ha)).elim (hc₁.2.1 a) (hc₂.2.1 a), ?_⟩
    · rw [hdom_eq]
      have h1 : cardM (domM p₁) ∈ₘ lam := by rw [← cardM_eq_self hlam.1]; exact cardM_lt_iff.mpr hc₁.2.2
      have h2 : cardM (domM p₂) ∈ₘ lam := by rw [← cardM_eq_self hlam.1]; exact cardM_lt_iff.mpr hc₂.2.2
      by_cases h12 : IsFiniteM (domM p₁) ∧ IsFiniteM (domM p₂)
      · exact cardM_lt_iff.mp (by rw [cardM_eq_self hlam.1]; exact hlam.2 _ (isFiniteM_iff_cardM_mem_omegaM.mp (isFiniteM_union h12.1 h12.2)))
      · rcases ord_trichotomy (cardM_isCardinal (domM p₁)).1 (cardM_isCardinal (domM p₂)).1 with hlt | heq | hgt
        · have hinf2 : IsInfCardinalM (cardM (domM p₂)) := ⟨cardM_isCardinal _, by
            by_contra hnot
            have hfin2 : IsFiniteM (domM p₂) := isFiniteM_iff_cardM_mem_omegaM.mpr (by
              rcases ord_trichotomy (cardM_isCardinal (domM p₂)).1 omegaM_isOrdinal with h | h | h
              · exact h
              · exact (hnot (h ▸ subM_refl _)).elim
              · exact (hnot ((cardM_isCardinal _).1.1 _ h)).elim)
            have hfin1' : IsFiniteM (domM p₁) := isFiniteM_iff_cardM_mem_omegaM.mpr
              (omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin2) _ hlt)
            exact h12 ⟨hfin1', hfin2⟩⟩
          have hle : CardLeM (domM p₁ ∪ₘ domM p₂) (cardM (domM p₂)) :=
            cardLeM_union hinf2
              (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))) (cardLeM_of_subM ((cardM_isCardinal _).1.1 _ hlt)))
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
          exact cardLtM_of_le_cardLtM hlam hle (cardLtM_of_mem_cardinal hlam h2)
        · have hinf1 : IsInfCardinalM (cardM (domM p₁)) := ⟨cardM_isCardinal _, by
            by_contra hnot
            have hfin1' : IsFiniteM (domM p₁) := isFiniteM_iff_cardM_mem_omegaM.mpr (by
              rcases ord_trichotomy (cardM_isCardinal (domM p₁)).1 omegaM_isOrdinal with h | h | h
              · exact h
              · exact (hnot (h ▸ subM_refl _)).elim
              · exact (hnot ((cardM_isCardinal _).1.1 _ h)).elim)
            have hfin2 : IsFiniteM (domM p₂) := isFiniteM_iff_cardM_mem_omegaM.mpr (heq ▸ isFiniteM_iff_cardM_mem_omegaM.mp hfin1')
            exact h12 ⟨hfin1', hfin2⟩⟩
          have hle : CardLeM (domM p₁ ∪ₘ domM p₂) (cardM (domM p₁)) :=
            cardLeM_union hinf1
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
              (heq ▸ cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
          exact cardLtM_of_le_cardLtM hlam hle (cardLtM_of_mem_cardinal hlam h1)
        · have hinf1 : IsInfCardinalM (cardM (domM p₁)) := ⟨cardM_isCardinal _, by
            by_contra hnot
            have hfin1' : IsFiniteM (domM p₁) := isFiniteM_iff_cardM_mem_omegaM.mpr (by
              rcases ord_trichotomy (cardM_isCardinal (domM p₁)).1 omegaM_isOrdinal with h | h | h
              · exact h
              · exact (hnot (h ▸ subM_refl _)).elim
              · exact (hnot ((cardM_isCardinal _).1.1 _ h)).elim)
            have hfin2 : IsFiniteM (domM p₂) := isFiniteM_iff_cardM_mem_omegaM.mpr
              (omegaM_isOrdinal.1 _ (isFiniteM_iff_cardM_mem_omegaM.mp hfin1') _ hgt)
            exact h12 ⟨hfin1', hfin2⟩⟩
          have hle : CardLeM (domM p₁ ∪ₘ domM p₂) (cardM (domM p₁)) :=
            cardLeM_union hinf1
              (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _)))
              (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm (cardM_cardEq _))) (cardLeM_of_subM ((cardM_isCardinal _).1.1 _ hgt)))
          exact cardLtM_of_le_cardLtM hlam hle (cardLtM_of_mem_cardinal hlam h1)
  exact ⟨hmem,
    (ple_layerPoset_iff hlam hmem hp₁).mpr fun z hz => mem_unionM.mpr (Or.inl hz),
    (ple_layerPoset_iff hlam hmem hp₂).mpr fun z hz => mem_unionM.mpr (Or.inr hz)⟩
#print axioms layer_isClosed
#print axioms layer_union_compat
end E949.Layer