/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
-- Adapted from Xiang LevyProduct, arbitrary domain and sequence.
import PrepLayer
open FirstOrder FirstOrder.Language Erdos1127
open scoped FirstOrder
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
namespace E949.Layer
variable {M : Type*} [L_ZFC.Structure M] [hM : M ⊨ ZFC]
def regularOn (θ I : M) := ∀ j : M, j ∈ₘ I → IsRegularCardM (θ ⬝ₘ j)

noncomputable def ambient (D θ : M) := powersetM (D ×ₘ sUnionM (ranM θ))

def IsSliceCond (D θ I p : M) :=
  IsFuncM p I (ambient D θ) ∧ ∀ j : M, j ∈ₘ I → IsLayerCond (θ ⬝ₘ j) (θ ⬝ₘ j) D (p ⬝ₘ j)

lemma def2_layer (D θ : M) :
    Def2 M (fun j p => IsLayerCond (θ ⬝ₘ j) (θ ⬝ₘ j) D p) := by
  have fn : Def2 M (fun b p => IsFuncM p (domM p) b) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_domM (M := M))).and
      (show Def3 M (fun b p d => IsFuncM p d b) from
        Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := (![1,2,0] : Fin 3 → Fin 3)) def3_isFuncM)))
    exact h.iff_of_equiv fun _ _ => by simp
  have lt : Def2 M (fun b p => CardLtM (domM p) b) := by
    have h := Def2.ex_of_def3 ((Def3.of_def2_12 (defFn1_domM (M := M))).and (Def3.of_def2_02 def2_cardLtM.swap))
    exact h.iff_of_equiv fun _ _ => by simp
  have base := fn.and ((Def2.of_def1_right (Def1.comp_fn defFn1_domM (Def1.of_def2_right D def2_subM))).and lt)
  have h := Def2.ex_of_def3 ((Def3.of_def2_02 (DefFn2.fix_left defFn2_appM θ)).and (Def3.of_def2_12 base.swap))
  exact h.iff_of_equiv fun _ _ => by simp [IsLayerCond]

lemma cond_ambient {D θ j p : M} (hj : j ∈ₘ domM θ)
    (c : IsLayerCond (θ ⬝ₘ j) (θ ⬝ₘ j) D p) (hθ : IsFuncM θ (domM θ) (ranM θ)) : p ∈ₘ ambient D θ := by
  apply mem_powersetM.mpr
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prodM.mp (c.1.1 z hz)
  exact mem_prodM.mpr ⟨a,c.2.1 _ ha,b,mem_sUnionM.mpr ⟨_,appM_mem hθ hj,hb⟩,rfl⟩

lemma isKappaClosedM_mono {ℙ : ForcingPoset M} {κ₁ κ₂ : M}
    (hcl : IsKappaClosedM ℙ κ₂) (hκ₁ : IsInfCardinalM κ₁) (hle : κ₁ ⊆ₘ κ₂) :
    IsKappaClosedM ℙ κ₁ :=
  ⟨hκ₁, fun γ f hγord hγ hf hdec => hcl.2 γ f hγord (hle γ hγ) hf hdec⟩
lemma def1_isSliceCond (D κ_seq I : M) : Def1 M (IsSliceCond D κ_seq I) := by
  have h1 : Def1 M (fun p => IsFuncM p I (ambient D κ_seq)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => (xs 1 = I ∧ xs 2 = ambient D κ_seq) ∧ IsFuncM (xs 0) (xs 1) (xs 2)) :=
      ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1]) (Def1.eq_const I))).and
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2]) (Def1.eq_const (ambient D κ_seq))))).and
      def3_isFuncM
    have h2 := (Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
    exact (Definable.ex h2).iff_of_equiv fun xs => by simp [Fin.snoc]
  have h2 : Def1 M (fun p => ∀ j : M, j ∈ₘ I → IsLayerCond (κ_seq ⬝ₘ j) (κ_seq ⬝ₘ j) D (p ⬝ₘ j)) := by
    have h3 : Definable M (fun xs : Fin 3 → M => (xs 0 ⬝ₘ xs 1) = xs 2 ∧ IsLayerCond (κ_seq ⬝ₘ xs 1) (κ_seq ⬝ₘ xs 1) D (xs 2)) :=
      Definable.and defFn2_appM
        (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2]) (def2_layer D κ_seq)))
    exact Def1.all_of_def2 ((Def2.of_def1_right (Def1.mem_const I)).imp ((Definable.ex h3).iff_of_equiv fun xs => by simp [Fin.snoc]))
  exact h1.and h2

/-- Ordering on `slicePoset κ_seq I`: coordinatewise reverse inclusion `∀ j ∈ₘ I, p ⬝ₘ j ⊆ₘ q ⬝ₘ j`. -/
def sliceLe (I q p : M) : Prop :=
  ∀ j : M, j ∈ₘ I → (p ⬝ₘ j) ⊆ₘ (q ⬝ₘ j)

lemma def2_sliceLe (I : M) : Def2 M (sliceLe I) := by
  have h5 : Definable M (fun xs : Fin 5 → M => ((xs 1 ⬝ₘ xs 2) = xs 3 ∧ (xs 0 ⬝ₘ xs 2) = xs 4) ∧ xs 3 ⊆ₘ xs 4) :=
    ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![1, 2, 3]) defFn2_appM)).and
      (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![0, 2, 4]) defFn2_appM))).and
    (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) def2_subM))
  have h4 := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  have h3 : Def3 M (fun q p j => (p ⬝ₘ j) ⊆ₘ (q ⬝ₘ j)) := (Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
  exact Def2.all_of_def3 ((Def3.of_def1_2 (Def1.mem_const I)).imp h3)

/-- The full-support Levy collapse slice poset `∏_{j ∈ₘ I} Col(λ_j, <κ_j)` for any `I ⊆ₘ ωₘ`. -/
noncomputable def slicePoset (D : M) {κ_seq I : M} (hκ : regularOn κ_seq I) :
    ForcingPoset M where
  P := sepM (funsM I (ambient D κ_seq)) (def1_isSliceCond D κ_seq I)
  le := sepM ((sepM (funsM I (ambient D κ_seq)) (def1_isSliceCond D κ_seq I)) ×ₘ
              (sepM (funsM I (ambient D κ_seq)) (def1_isSliceCond D κ_seq I)))
    (def1_of_def2_fst_snd (def2_sliceLe I))
  one := mkFuncM I (DefFn1.const (emptyM M))
  le_sub := sepM_sub _
  one_mem := by
    have h0_cond : ∀ j : M, j ∈ₘ I → IsLayerCond (κ_seq ⬝ₘ j) (κ_seq ⬝ₘ j) D (emptyM M) := fun j hj =>
      (mem_layerPoset_iff (hκ j hj).1).mp (layerPoset (D := D) (μ := κ_seq ⬝ₘ j) (hκ j hj).1).one_mem
    have h0_amb : emptyM M ∈ₘ ambient D κ_seq := by
      rw [ambient, mem_powersetM]; exact fun _ h => (notMem_emptyM _ h).elim
    have hfn : IsFuncM (mkFuncM I (DefFn1.const (emptyM M))) I (ambient D κ_seq) :=
      isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0_amb
    rw [mem_sepM, mem_funsM]
    refine ⟨hfn, hfn, fun j hj => ?_⟩
    rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    exact h0_cond j hj
  refl := fun p hp => by
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, p, hp, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact fun _ _ => subM_refl _⟩
  trans := fun p q r hpq hqr => by
    obtain ⟨hpq_p, h1⟩ := (mem_sepM _).mp hpq
    obtain ⟨hqr_p, h2⟩ := (mem_sepM _).mp hqr
    rw [fstM_opairM, sndM_opairM] at h1 h2
    have hp : p ∈ₘ sepM (funsM I (ambient D κ_seq)) (def1_isSliceCond D κ_seq I) := by
      rcases mem_prodM.mp hpq_p with ⟨a, ha, _, _, heq⟩; exact (opairM_inj heq).1 ▸ ha
    have hr : r ∈ₘ sepM (funsM I (ambient D κ_seq)) (def1_isSliceCond D κ_seq I) := by
      rcases mem_prodM.mp hqr_p with ⟨_, _, b, hb, heq⟩; exact (opairM_inj heq).2 ▸ hb
    rw [mem_sepM]
    exact ⟨mem_prodM.mpr ⟨p, hp, r, hr, rfl⟩, by rw [fstM_opairM, sndM_opairM]; exact fun j hj => subM_trans (h2 j hj) (h1 j hj)⟩
  le_one := fun p hp => by
    have h0_amb : emptyM M ∈ₘ ambient D κ_seq := by
      rw [ambient, mem_powersetM]; exact fun _ h => (notMem_emptyM _ h).elim
    have hfn : IsFuncM (mkFuncM I (DefFn1.const (emptyM M))) I (ambient D κ_seq) :=
      isFuncM_mkFuncM (DefFn1.const (emptyM M)) fun _ _ => h0_amb
    have hone : mkFuncM I (DefFn1.const (emptyM M)) ∈ₘ sepM (funsM I (ambient D κ_seq)) (def1_isSliceCond D κ_seq I) := by
      rw [mem_sepM, mem_funsM]
      refine ⟨hfn, hfn, fun j hj => ?_⟩
      rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
      exact (mem_layerPoset_iff (hκ j hj).1).mp
        (layerPoset (D := D) (μ := κ_seq ⬝ₘ j) (hκ j hj).1).one_mem
    rw [mem_sepM]
    refine ⟨mem_prodM.mpr ⟨p, hp, mkFuncM I (DefFn1.const (emptyM M)), hone, rfl⟩, ?_⟩
    rw [fstM_opairM, sndM_opairM]
    intro j hj
    rw [appM_mkFuncM (DefFn1.const (emptyM M)) (fun _ _ => h0_amb) hj]
    exact fun _ h => (notMem_emptyM _ h).elim

lemma mem_slicePoset_iff (D : M) {κ_seq I p : M} (hκ : regularOn κ_seq I) :
    p ∈ₘ (slicePoset D hκ).P ↔ IsSliceCond D κ_seq I p := by
  dsimp only [slicePoset]; rw [mem_sepM, mem_funsM]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma ple_slicePoset_iff (D : M) {κ_seq I q p : M} (hκ : regularOn κ_seq I)
    (hq : q ∈ₘ (slicePoset D hκ).P) (hp : p ∈ₘ (slicePoset D hκ).P) :
    ple (slicePoset D hκ) q p ↔ ∀ j : M, j ∈ₘ I → (p ⬝ₘ j) ⊆ₘ (q ⬝ₘ j) := by
  dsimp only [ple, slicePoset]; rw [mem_sepM]
  refine ⟨fun h => ?_, fun h => ⟨mem_prodM.mpr ⟨q, hq, p, hp, rfl⟩, ?_⟩⟩
  · have h' := h.2; rwa [fstM_opairM, sndM_opairM] at h'
  · rwa [fstM_opairM, sndM_opairM]

theorem slice_isClosed (D : M) {κ_seq I θ : M} (hκ : regularOn κ_seq I)
    (hseq : IsFuncM κ_seq (domM κ_seq) (ranM κ_seq)) (hI : I ⊆ₘ domM κ_seq) (hθ : IsRegularCardM θ) (hθ_le : ∀ j : M, j ∈ₘ I → θ ⊆ₘ (κ_seq ⬝ₘ j)) :
    IsKappaClosedM (slicePoset D hκ) θ := by
  let ℙ := slicePoset D hκ
  refine ⟨hθ.1, fun γ f hγord hγ hf hdec => ?_⟩
  -- Define `q ⬝ₘ j := ⋃_{α ∈ₘ γ} ((f ⬝ₘ α) ⬝ₘ j)` for each `j ∈ₘ I`!
  let coordFn : M → M := fun j => sUnionM (imageM γ (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM j)))
  have hcoord_def : DefFn1 M coordFn := by
    have h3 : Def3 M (fun j C z => z ∈ₘ C ↔ ∃ α : M, α ∈ₘ γ ∧ z ∈ₘ ((f ⬝ₘ α) ⬝ₘ j)) := by
      have h4 : Definable M (fun xs : Fin 4 → M => xs 3 ∈ₘ γ ∧ xs 2 ∈ₘ ((f ⬝ₘ xs 3) ⬝ₘ xs 0)) := by
        have h6 : Definable M (fun xs : Fin 6 → M =>
            ((f ⬝ₘ xs 3) = xs 4 ∧ (xs 4 ⬝ₘ xs 0) = xs 5) ∧ xs 2 ∈ₘ xs 5) :=
          ((Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3, 4]) (DefFn2.fix_left defFn2_appM f))).and
            (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![4, 0, 5]) defFn2_appM))).and
          (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![2, 5]) Def2.mem))
        have h5 := (Definable.ex h6).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        have hm := (Definable.ex h5).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl
        exact (Definable.iff_of_equiv (fun xs => by simp) (Definable.reindex (g := ![3]) (Def1.mem_const γ))).and hm
      exact (Def3.of_def2_12 Def2.mem.swap).iff ((Definable.ex h4).iff_of_equiv fun xs => by simp [Fin.snoc]; rfl)
    exact (Def2.all_of_def3 h3).iff_of_equiv fun j C => by
      constructor
      · intro h; apply extM; intro z
        rw [mem_sUnionM]
        refine Iff.trans ?_ (h z).symm
        constructor
        · rintro ⟨X, hX, hzX⟩; rcases (mem_imageM _).mp hX with ⟨α, hαγ, rfl⟩; exact ⟨α, hαγ, hzX⟩
        · rintro ⟨α, hαγ, hzα⟩; exact ⟨(f ⬝ₘ α) ⬝ₘ j, (mem_imageM _).mpr ⟨α, hαγ, rfl⟩, hzα⟩
      · rintro rfl z; rw [mem_sUnionM]
        exact ⟨fun ⟨X, hX, hzX⟩ => let ⟨α, hαγ, heq⟩ := (mem_imageM _).mp hX; ⟨α, hαγ, heq ▸ hzX⟩,
               fun ⟨α, hαγ, hzα⟩ => ⟨(f ⬝ₘ α) ⬝ₘ j, (mem_imageM _).mpr ⟨α, hαγ, rfl⟩, hzα⟩⟩
  -- For each `j ∈ₘ I`, `coordFn j` is a lower bound in `Col(λ_j, <κ_j)` (by `layer_isClosed`!)!
  have hcoord_good : ∀ j : M, j ∈ₘ I →
      IsLayerCond (κ_seq ⬝ₘ j) (κ_seq ⬝ₘ j) D (coordFn j) ∧
      ∀ α : M, α ∈ₘ γ → ((f ⬝ₘ α) ⬝ₘ j) ⊆ₘ coordFn j := fun j hj => by
    have hlamj := hκ j hj
    have hcl := isKappaClosedM_mono (layer_isClosed (D := D) (μ := κ_seq ⬝ₘ j) hlamj) hθ.1 (hθ_le j hj)
    let fj := mkFuncM γ (DefFn1.comp (DefFn2.fix_left defFn2_appM f) (DefFn2.fix_right defFn2_appM j))
    have hfj_val : ∀ α : M, α ∈ₘ γ → ((f ⬝ₘ α) ⬝ₘ j) ∈ₘ (layerPoset (D := D) (μ := κ_seq ⬝ₘ j) hlamj.1).P := fun α hα =>
      (mem_layerPoset_iff hlamj.1).mpr (((mem_slicePoset_iff D hκ).mp (appM_mem hf hα)).2 j hj)
    have hfj_fn : IsFuncM fj γ (layerPoset (D := D) (μ := κ_seq ⬝ₘ j) hlamj.1).P := isFuncM_mkFuncM _ hfj_val
    have hfj_dec : ∀ α β : M, α ∈ₘ γ → β ∈ₘ γ → α ∈ₘ β →
        ple (layerPoset (D := D) (μ := κ_seq ⬝ₘ j) hlamj.1) (fj ⬝ₘ β) (fj ⬝ₘ α) := fun α β hα hβ hαβ => by
      rw [appM_mkFuncM _ hfj_val hα, appM_mkFuncM _ hfj_val hβ,
          ple_layerPoset_iff hlamj.1 (hfj_val β hβ) (hfj_val α hα)]
      exact ((ple_slicePoset_iff D hκ (appM_mem hf hβ) (appM_mem hf hα)).mp (hdec α β hα hβ hαβ)) j hj
    -- Note `sUnionM (ranM fj) = coordFn j`, and `layer_isClosed` actually produces `sUnionM (ranM fj)`!
    -- Even better: `hcl.2` gives SOME `r ∈ₘ Col(λ_j, <κ_j)` with `coordFn j ⊆ₘ r`, so `coordFn j` is a subset of a valid condition!
    obtain ⟨r, hr_mem, hr_bd⟩ := hcl.2 γ fj hγord hγ hfj_fn hfj_dec
    have hrc := (mem_layerPoset_iff hlamj.1).mp hr_mem
    have hc_sub_r : coordFn j ⊆ₘ r := fun z hz => by
      rcases mem_sUnionM.mp hz with ⟨X, hX, hzX⟩
      rcases (mem_imageM _).mp hX with ⟨α, hα, rfl⟩
      have hsub := (ple_layerPoset_iff hlamj.1 hr_mem (hfj_val α hα)).mp (by
        have h := hr_bd α hα; rwa [appM_mkFuncM _ hfj_val hα] at h)
      exact hsub z hzX
    have hdom_sub : domM (coordFn j) ⊆ₘ domM r := fun a ha => by
      rcases mem_domM.mp ha with ⟨b, hb⟩; exact mem_domM.mpr ⟨b, hc_sub_r _ hb⟩
    have hc_fn : IsFuncM (coordFn j) (domM (coordFn j)) (κ_seq ⬝ₘ j) := by
      refine ⟨fun z hz => ?_, fun a ha => ?_⟩
      · rcases mem_prodM.mp (hrc.1.1 z (hc_sub_r z hz)) with ⟨a, _, b, hb, rfl⟩
        exact mem_prodM.mpr ⟨a, mem_domM.mpr ⟨b, hz⟩, b, hb, rfl⟩
      · rcases mem_domM.mp ha with ⟨b, hb⟩
        obtain ⟨b0, hb0μ, hb0r, huniq⟩ := hrc.1.2 a (hdom_sub a ha)
        have hbeq : b = b0 := huniq b (hc_sub_r _ hb)
        exact ⟨b, hbeq ▸ hb0μ, hb, fun b' hb' => (huniq b' (hc_sub_r _ hb')).trans hbeq.symm⟩
    refine ⟨⟨hc_fn, subM_trans hdom_sub hrc.2.1,
      cardLtM_of_le_cardLtM hlamj.1 (cardLeM_of_subM hdom_sub) hrc.2.2⟩, fun α hα z hz =>
      mem_sUnionM.mpr ⟨(f ⬝ₘ α) ⬝ₘ j, (mem_imageM _).mpr ⟨α, hα, rfl⟩, hz⟩⟩
  let q := mkFuncM I hcoord_def
  have hq_val : ∀ j : M, j ∈ₘ I → coordFn j ∈ₘ ambient D κ_seq := fun j hj =>
    cond_ambient (hI j hj) (hcoord_good j hj).1 hseq
  have hq_mem : q ∈ₘ ℙ.P := by
    rw [mem_slicePoset_iff D hκ]
    refine ⟨isFuncM_mkFuncM hcoord_def hq_val, fun j hj => ?_⟩
    rw [appM_mkFuncM hcoord_def hq_val hj]
    exact (hcoord_good j hj).1
  refine ⟨q, hq_mem, fun α hα => (ple_slicePoset_iff D hκ hq_mem (appM_mem hf hα)).mpr fun j hj => ?_⟩
  rw [appM_mkFuncM hcoord_def hq_val hj]
  exact (hcoord_good j hj).2 α hα
#print axioms slice_isClosed
theorem slice_compat (D : M) {θ I p q : M} (hθ : regularOn θ I)
    (hp : p ∈ₘ (slicePoset D hθ).P) (hq : q ∈ₘ (slicePoset D hθ).P)
    (agr : ∀ i, i ∈ₘ I → ∀ a : M, a ∈ₘ domM (p ⬝ₘ i) → a ∈ₘ domM (q ⬝ₘ i) →
      ((p ⬝ₘ i) ⬝ₘ a) = ((q ⬝ₘ i) ⬝ₘ a)) :
    Forcing.compat (slicePoset D hθ) p q := by
  have pc := (mem_slicePoset_iff D hθ).mp hp
  have qc := (mem_slicePoset_iff D hθ).mp hq
  have uf := DefFn1.comp2 (DefFn2.fix_left defFn2_appM p) (DefFn2.fix_left defFn2_appM q) defFn2_unionM
  have val : ∀ i : M, i ∈ₘ I → ((p ⬝ₘ i) ∪ₘ (q ⬝ₘ i)) ∈ₘ ambient D θ := by
    intro i hi
    apply mem_powersetM.mpr
    intro z hz
    exact (mem_unionM.mp hz).elim ((mem_powersetM.mp (appM_mem pc.1 hi)) z)
      ((mem_powersetM.mp (appM_mem qc.1 hi)) z)
  let r := mkFuncM I uf
  have eq : ∀ i, i ∈ₘ I → (r ⬝ₘ i) = ((p ⬝ₘ i) ∪ₘ (q ⬝ₘ i)) :=
    fun i hi => appM_mkFuncM uf val hi
  have hr : r ∈ₘ (slicePoset D hθ).P := by
    refine (mem_slicePoset_iff D hθ).mpr ⟨isFuncM_mkFuncM uf val,fun i hi => ?_⟩
    rw [eq i hi]
    have inf := (hθ i hi).1
    exact (mem_layerPoset_iff inf).mp (layer_union_compat inf
      ((mem_layerPoset_iff inf).mpr (pc.2 i hi)) ((mem_layerPoset_iff inf).mpr (qc.2 i hi)) (agr i hi)).1
  refine ⟨r,hr,(ple_slicePoset_iff D hθ hr hp).mpr ?_,(ple_slicePoset_iff D hθ hr hq).mpr ?_⟩
  · intro i hi
    rw [eq i hi]
    exact fun _ hz => mem_unionM.mpr (Or.inl hz)
  · intro i hi
    rw [eq i hi]
    exact fun _ hz => mem_unionM.mpr (Or.inr hz)

#print axioms slice_compat
end E949.Layer
