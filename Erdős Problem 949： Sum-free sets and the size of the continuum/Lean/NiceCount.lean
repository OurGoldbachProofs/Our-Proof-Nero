import CHRequests
import CHFunMono
import Erdos1127.Forcing.Cardinals

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Nice
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]

/-- Ground-model codes for nice names: countable sets of (number,condition) pairs. -/
noncomputable def names (ℙ : ForcingPoset M) : M :=
  CHStage.smallSub (omegaM M ×ₘ ℙ.P)

theorem names_bound (ℙ : ForcingPoset M) {κ : M} (hκ : IsInfCardinalM κ)
    (hp : CardLeM ℙ.P κ) (power : CardLeM (funsM (omegaM M) κ) κ) :
    CardLeM (names ℙ) κ :=
  CHStage.smallSub_bound hκ (cardLeM_trans
    (CHStage.funs_mono (cardLeM_prod hκ (cardLeM_of_subM hκ.2) hp)) power)

theorem embed_cardLe (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {X Y : M} (h : CardLeM X Y) : CardLeM (embedG ℙ hG X) (embedG ℙ hG Y) := by
  obtain ⟨f,hf,inj⟩ := h
  refine ⟨embedG ℙ hG f,(embedG_isFuncM ℙ hG).mpr hf,?_⟩
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := (mem_embedG_iff ℙ hG a X).mp ha
  obtain ⟨y,hy,rfl⟩ := (mem_embedG_iff ℙ hG b X).mp hb
  rw [embedG_appM ℙ hG hf hx,embedG_appM ℙ hG hf hy] at he
  exact congrArg _ (inj x hx y hy ((embedG_inj ℙ hG).mp he))

/-- An internally definable decoding map covers the reals of the extension.
Only its range on embedded codes matters, so stray outputs may be arbitrary. -/
theorem decoded_bound (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {κ : M} (count : CardLeM (names ℙ) κ)
    {decode : ForcingExt ℙ hG → ForcingExt ℙ hG} (defDecode : DefFn1 _ decode)
    (cover : ∀ x : ForcingExt ℙ hG, x ⊆ₘ omegaM (ForcingExt ℙ hG) →
      ∃ K : M, K ∈ₘ names ℙ ∧ decode (embedG ℙ hG K) = x) :
    CardLeM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG κ) := by
  apply cardLeM_trans _ (CHStage.image_bound defDecode (embed_cardLe ℙ hG count))
  apply cardLeM_of_subM
  intro x hx
  obtain ⟨K,hK,eq⟩ := cover x (mem_powersetM.mp hx)
  exact (mem_imageM defDecode).mpr ⟨embedG ℙ hG K,(embedG_mem_iff ℙ hG).mpr hK,eq⟩

theorem continuum_bound (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)
    {κ : M} (hκ : IsInfCardinalM κ) (hp : CardLeM ℙ.P κ)
    (power : CardLeM (funsM (omegaM M) κ) κ)
    {decode : ForcingExt ℙ hG → ForcingExt ℙ hG} (defDecode : DefFn1 _ decode)
    (cover : ∀ x : ForcingExt ℙ hG, x ⊆ₘ omegaM (ForcingExt ℙ hG) →
      ∃ K : M, K ∈ₘ names ℙ ∧ decode (embedG ℙ hG K) = x) :
    CardLeM (powersetM (omegaM (ForcingExt ℙ hG))) (embedG ℙ hG κ) :=
  decoded_bound ℙ hG (names_bound ℙ hκ hp power) defDecode cover

#print axioms names_bound
#print axioms continuum_bound
end E949.Nice
