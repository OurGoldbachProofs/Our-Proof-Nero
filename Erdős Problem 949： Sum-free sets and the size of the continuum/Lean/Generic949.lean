import Erdos1127.Forcing.Cardinals
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

noncomputable def genericSpectrum (s : M) : ForcingExt ℙ hG :=
  sUnionM (imageM (mkExt ℙ hG ⟨Gdot ℙ, isPName_Gdot ℙ⟩)
    (DefFn2.fix_left defFn2_appM (embedG ℙ hG s)))

theorem mem_genericSpectrum {s Y : M} (hs : IsFuncM s ℙ.P Y)
    (x : ForcingExt ℙ hG) :
    x ∈ₘ genericSpectrum ℙ hG s ↔
      ∃ p ∈ G, ∃ y : M, y ∈ₘ (s ⬝ₘ p) ∧ x = embedG ℙ hG y := by
  rw [genericSpectrum,mem_sUnionM]
  constructor
  · rintro ⟨a,ha,hx⟩
    obtain ⟨q,hq,rfl⟩ := (mem_imageM _).mp ha
    obtain ⟨p,hp,rfl⟩ := (mem_Gdot_iff ℙ hG q).mp hq
    rw [embedG_appM ℙ hG hs (hG.sub_P _ hp)] at hx
    exact ⟨p,hp,(mem_embedG_iff ℙ hG _ _).mp hx⟩
  · rintro ⟨p,hp,y,hy,rfl⟩
    refine ⟨_,(mem_imageM _).mpr ⟨embedG ℙ hG p,(mem_Gdot_iff ℙ hG _).mpr ⟨p,hp,rfl⟩,rfl⟩,?_⟩
    rw [embedG_appM ℙ hG hs (hG.sub_P _ hp)]
    exact (embedG_mem_iff ℙ hG).mpr hy

theorem generic_free {s Y : M} (hs : IsFuncM s ℙ.P Y)
    (mono : ∀ p : M, p ∈ₘ ℙ.P → ∀ q : M, q ∈ₘ ℙ.P → ple ℙ q p →
      ∀ x : M, x ∈ₘ (s ⬝ₘ p) → x ∈ₘ (s ⬝ₘ q))
    (add : M → M → M)
    (free : ∀ p : M, p ∈ₘ ℙ.P → ∀ x : M, x ∈ₘ (s ⬝ₘ p) →
      ∀ y : M, y ∈ₘ (s ⬝ₘ p) → ¬ add x y ∈ₘ (s ⬝ₘ p))
    (x y : M) (hx : embedG ℙ hG x ∈ₘ genericSpectrum ℙ hG s)
    (hy : embedG ℙ hG y ∈ₘ genericSpectrum ℙ hG s) :
    ¬ embedG ℙ hG (add x y) ∈ₘ genericSpectrum ℙ hG s := by
  have pick : ∀ z : M, embedG ℙ hG z ∈ₘ genericSpectrum ℙ hG s →
      ∃ p ∈ G, z ∈ₘ (s ⬝ₘ p) := by
    intro z hz
    obtain ⟨p,hp,w,hw,he⟩ := (mem_genericSpectrum ℙ hG hs _).mp hz
    exact ⟨p,hp,((embedG_inj ℙ hG).mp he).symm ▸ hw⟩
  intro hz
  obtain ⟨p,hp,hpx⟩ := pick x hx
  obtain ⟨q,hq,hqy⟩ := pick y hy
  obtain ⟨r,hr,hrz⟩ := pick _ hz
  obtain ⟨u,hu,up,uq⟩ := hG.compat hp hq
  obtain ⟨v,hv,vu,vr⟩ := hG.compat hu hr
  have lift := mono u (hG.sub_P _ hu) v (hG.sub_P _ hv) vu
  exact free v (hG.sub_P _ hv) x (lift x (mono p (hG.sub_P _ hp) u (hG.sub_P _ hu) up x hpx))
    y (lift y (mono q (hG.sub_P _ hq) u (hG.sub_P _ hu) uq y hqy))
    (mono r (hG.sub_P _ hr) v (hG.sub_P _ hv) vr _ hrz)
#print axioms generic_free
end E949
