/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Modified for generalized slices.
import PrepLayerSlice
import PrepProduct
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]
noncomputable def slice_split_iso (D : M) {κ_seq I₁ I₂ : M}
    (hI₁ : regularOn κ_seq I₁) (hI₂ : regularOn κ_seq I₂) (hdisj : ∀ j : M, j ∈ₘ I₁ → ¬ (j ∈ₘ I₂)) :
    ForcingPosetIso
      (slicePoset D (show regularOn κ_seq (I₁ ∪ₘ I₂) from fun j hj => (mem_unionM.mp hj).elim (hI₁ j) (hI₂ j)))
      (prodPoset (slicePoset D hI₁) (slicePoset D hI₂)) := by
  let hU : regularOn κ_seq (I₁ ∪ₘ I₂) := fun j hj => (mem_unionM.mp hj).elim (hI₁ j) (hI₂ j)
  let ℙ := slicePoset D hU
  let ℚ₁ := slicePoset D hI₁
  let ℚ₂ := slicePoset D hI₂
  let Φ : M → M := fun p => opairM (restrictM p I₁) (restrictM p I₂)
  have hΦ_def : DefFn1 M Φ :=
    DefFn1.comp2 (DefFn2.fix_right defFn2_restrictM I₁) (DefFn2.fix_right defFn2_restrictM I₂) defFn2_opairM
  have hI₁_sub : I₁ ⊆ₘ (I₁ ∪ₘ I₂) := fun j hj => mem_unionM.mpr (Or.inl hj)
  have hI₂_sub : I₂ ⊆ₘ (I₁ ∪ₘ I₂) := fun j hj => mem_unionM.mpr (Or.inr hj)
  have hΦ_val : ∀ p : M, p ∈ₘ ℙ.P → Φ p ∈ₘ (prodPoset ℚ₁ ℚ₂).P := fun p hp => by
    have hpc := (mem_slicePoset_iff D hU).mp hp
    refine mem_prodM.mpr ⟨restrictM p I₁, (mem_slicePoset_iff D hI₁).mpr ⟨isFuncM_restrict hpc.1 hI₁_sub, fun j hj => ?_⟩,
      restrictM p I₂, (mem_slicePoset_iff D hI₂).mpr ⟨isFuncM_restrict hpc.1 hI₂_sub, fun j hj => ?_⟩, rfl⟩
    · rw [appM_restrict hpc.1 hI₁_sub hj]; exact hpc.2 j (hI₁_sub j hj)
    · rw [appM_restrict hpc.1 hI₂_sub hj]; exact hpc.2 j (hI₂_sub j hj)
  refine ⟨mkFuncM ℙ.P hΦ_def, ⟨⟨isFuncM_mkFuncM hΦ_def hΦ_val, fun p₁ hp₁ p₂ hp₂ heq => ?_⟩, fun y hy => ?_⟩,
    fun q p hq hp => ?_, ?_⟩
  · rw [appM_mkFuncM hΦ_def hΦ_val hp₁, appM_mkFuncM hΦ_def hΦ_val hp₂] at heq
    obtain ⟨heq₁, heq₂⟩ := opairM_inj heq
    have hc₁ := (mem_slicePoset_iff D hU).mp hp₁
    have hc₂ := (mem_slicePoset_iff D hU).mp hp₂
    refine func_extM hc₁.1 hc₂.1 fun j hj => ?_
    rcases mem_unionM.mp hj with h1 | h2
    · rw [← appM_restrict hc₁.1 hI₁_sub h1, ← appM_restrict hc₂.1 hI₁_sub h1, heq₁]
    · rw [← appM_restrict hc₁.1 hI₂_sub h2, ← appM_restrict hc₂.1 hI₂_sub h2, heq₂]
  · rcases mem_prodM.mp hy with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    have hc₁ := (mem_slicePoset_iff D hI₁).mp hp₁
    have hc₂ := (mem_slicePoset_iff D hI₂).mp hp₂
    let p := p₁ ∪ₘ p₂
    have hp_fn : IsFuncM p (I₁ ∪ₘ I₂) (ambient D κ_seq) := by
      refine ⟨fun z hz => (mem_unionM.mp hz).elim
        (fun h => by rcases mem_prodM.mp (hc₁.1.1 z h) with ⟨a, ha, b, hb, rfl⟩; exact mem_prodM.mpr ⟨a, hI₁_sub a ha, b, hb, rfl⟩)
        (fun h => by rcases mem_prodM.mp (hc₂.1.1 z h) with ⟨a, ha, b, hb, rfl⟩; exact mem_prodM.mpr ⟨a, hI₂_sub a ha, b, hb, rfl⟩),
        fun j hj => ?_⟩
      rcases mem_unionM.mp hj with h1 | h2
      · obtain ⟨b, hb, hmem, huniq⟩ := hc₁.1.2 j h1
        refine ⟨b, hb, mem_unionM.mpr (Or.inl hmem), fun b' hb' => (mem_unionM.mp hb').elim (huniq b') fun h => ?_⟩
        rcases mem_prodM.mp (hc₂.1.1 _ h) with ⟨j', hj', _, _, heq⟩
        exact (hdisj j h1 ((opairM_inj heq).1 ▸ hj')).elim
      · obtain ⟨b, hb, hmem, huniq⟩ := hc₂.1.2 j h2
        refine ⟨b, hb, mem_unionM.mpr (Or.inr hmem), fun b' hb' => (mem_unionM.mp hb').elim (fun h => ?_) (huniq b')⟩
        rcases mem_prodM.mp (hc₁.1.1 _ h) with ⟨j', hj', _, _, heq⟩
        exact (hdisj j ((opairM_inj heq).1 ▸ hj') h2).elim
    have hp_mem : p ∈ₘ ℙ.P := by
      rw [mem_slicePoset_iff D hU]
      refine ⟨hp_fn, fun j hj => ?_⟩
      rcases mem_unionM.mp hj with h1 | h2
      · have heq : (p ⬝ₘ j) = (p₁ ⬝ₘ j) := appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inl (opairM_appM_mem hc₁.1 h1)))
        rw [heq]; exact hc₁.2 j h1
      · have heq : (p ⬝ₘ j) = (p₂ ⬝ₘ j) := appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inr (opairM_appM_mem hc₂.1 h2)))
        rw [heq]; exact hc₂.2 j h2
    refine ⟨p, hp_mem, ?_⟩
    rw [appM_mkFuncM hΦ_def hΦ_val hp_mem]
    have hr₁ : restrictM p I₁ = p₁ := func_extM (isFuncM_restrict hp_fn hI₁_sub) hc₁.1 fun j hj => by
      rw [appM_restrict hp_fn hI₁_sub hj]; exact appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inl (opairM_appM_mem hc₁.1 hj)))
    have hr₂ : restrictM p I₂ = p₂ := func_extM (isFuncM_restrict hp_fn hI₂_sub) hc₂.1 fun j hj => by
      rw [appM_restrict hp_fn hI₂_sub hj]; exact appM_eq_of_mem hp_fn (mem_unionM.mpr (Or.inr (opairM_appM_mem hc₂.1 hj)))
    dsimp only [Φ]; rw [hr₁, hr₂]
  · rw [appM_mkFuncM hΦ_def hΦ_val hq, appM_mkFuncM hΦ_def hΦ_val hp]
    dsimp only [Φ]
    rw [ple_prodPoset_iff, ple_slicePoset_iff D hU hq hp]
    have hqc := (mem_slicePoset_iff D hU).mp hq
    have hpc := (mem_slicePoset_iff D hU).mp hp
    have hq₁ : restrictM q I₁ ∈ₘ ℚ₁.P := by
      rcases mem_prodM.mp (hΦ_val q hq) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hp₁ : restrictM p I₁ ∈ₘ ℚ₁.P := by
      rcases mem_prodM.mp (hΦ_val p hp) with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hq₂ : restrictM q I₂ ∈ₘ ℚ₂.P := by
      rcases mem_prodM.mp (hΦ_val q hq) with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    have hp₂ : restrictM p I₂ ∈ₘ ℚ₂.P := by
      rcases mem_prodM.mp (hΦ_val p hp) with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    rw [ple_slicePoset_iff D hI₁ hq₁ hp₁, ple_slicePoset_iff D hI₂ hq₂ hp₂]
    constructor
    · intro h
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [appM_restrict hpc.1 hI₁_sub hj, appM_restrict hqc.1 hI₁_sub hj]; exact h j (hI₁_sub j hj)
      · rw [appM_restrict hpc.1 hI₂_sub hj, appM_restrict hqc.1 hI₂_sub hj]; exact h j (hI₂_sub j hj)
    · rintro ⟨h1, h2⟩ j hj
      rcases mem_unionM.mp hj with hj1 | hj2
      · have := h1 j hj1; rwa [appM_restrict hpc.1 hI₁_sub hj1, appM_restrict hqc.1 hI₁_sub hj1] at this
      · have := h2 j hj2; rwa [appM_restrict hpc.1 hI₂_sub hj2, appM_restrict hqc.1 hI₂_sub hj2] at this
  · rw [appM_mkFuncM hΦ_def hΦ_val ℙ.one_mem]
    dsimp only [Φ]
    have h0_amb : emptyM M ∈ₘ ambient D κ_seq := by
      rw [ambient, mem_powersetM]; exact fun _ h => (notMem_emptyM _ h).elim
    have hfn_U : IsFuncM ℙ.one (I₁ ∪ₘ I₂) (ambient D κ_seq) := ((mem_slicePoset_iff D hU).mp ℙ.one_mem).1
    have hr₁ : restrictM ℙ.one I₁ = ℚ₁.one :=
      func_extM (isFuncM_restrict hfn_U hI₁_sub) ((mem_slicePoset_iff D hI₁).mp ℚ₁.one_mem).1 fun j hj => by
        rw [appM_restrict hfn_U hI₁_sub hj]
        change (mkFuncM (I₁ ∪ₘ I₂) (DefFn1.const (emptyM M)) ⬝ₘ j) = (mkFuncM I₁ (DefFn1.const (emptyM M)) ⬝ₘ j)
        rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) (hI₁_sub j hj),
            appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    have hr₂ : restrictM ℙ.one I₂ = ℚ₂.one :=
      func_extM (isFuncM_restrict hfn_U hI₂_sub) ((mem_slicePoset_iff D hI₂).mp ℚ₂.one_mem).1 fun j hj => by
        rw [appM_restrict hfn_U hI₂_sub hj]
        change (mkFuncM (I₁ ∪ₘ I₂) (DefFn1.const (emptyM M)) ⬝ₘ j) = (mkFuncM I₂ (DefFn1.const (emptyM M)) ⬝ₘ j)
        rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) (hI₂_sub j hj),
            appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    rw [hr₁, hr₂]; rfl
#print axioms slice_split_iso
end E949.Layer

