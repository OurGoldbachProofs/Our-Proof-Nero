import BadName
import CHSelect
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    (ℙ : ForcingPoset M) {G : Set M} (hG : IsGenericFilter ℙ G)

theorem embed_eq_card {X Y : M} (h : CardEqM X Y) :
    CardEqM (embedG ℙ hG X) (embedG ℙ hG Y) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨embedG ℙ hG f,(embedG_isBijM ℙ hG).mpr hf⟩

theorem candidates_large {V E : M} (preserve : IsCardinalM (embedG ℙ hG (cardM V)))
    (sub : E ⊆ₘ V) {A : ForcingExt ℙ hG} (large : CardEqM A (embedG ℙ hG V))
    (cover : A ⊆ₘ embedG ℙ hG E) : CardEqM E V := by
  by_contra ne
  have lt : cardM E ∈ₘ cardM V := cardM_lt_iff.mpr ⟨cardLeM_of_subM sub,ne⟩
  apply not_cardLeM_of_ord_lt preserve ((embedG_mem_iff ℙ hG).mpr lt)
  exact cardLeM_trans (cardLeM_of_cardEqM (embed_eq_card ℙ hG (cardM_cardEq V)))
    (cardLeM_trans (cardLeM_of_cardEqM (cardEqM_symm large))
      (cardLeM_trans (cardLeM_of_subM cover)
        (cardLeM_of_cardEqM (embed_eq_card ℙ hG (cardEqM_symm (cardM_cardEq E))))))

/-- A pairing requirement entirely in the ground model. -/
def Pairing (V s : M) (add : M → M → M) :=
  ∀ E : M, E ⊆ₘ V → CardEqM E V → ∀ f : M → M, DefFn1 M f →
    (∀ x : M, x ∈ₘ E → f x ∈ₘ ℙ.P ∧ ¬ x ∈ₘ (s ⬝ₘ f x) ∧ ¬ add x x ∈ₘ (s ⬝ₘ f x)) →
    ∃ x : M, x ∈ₘ E ∧ ∃ y : M, y ∈ₘ E ∧ ∃ r : M,
      ple ℙ r (f x) ∧ ple ℙ r (f y) ∧ add x y ∈ₘ (s ⬝ₘ r)

theorem force_hit {V s Y : M} (hs : IsFuncM s ℙ.P Y)
    (preserve : IsCardinalM (embedG ℙ hG (cardM V)))
    {add : M → M → M} (ha : DefFn2 M add) (pair : Pairing ℙ V s add)
    (τ : PName ℙ) (sub : mkExt ℙ hG τ ⊆ₘ embedG ℙ hG V)
    (large : CardEqM (mkExt ℙ hG τ) (embedG ℙ hG V))
    (dis : ∀ z : ForcingExt ℙ hG, z ∈ₘ mkExt ℙ hG τ → ¬ z ∈ₘ genericSpectrum ℙ hG s) :
    ∃ x y : M, x ∈ₘ V ∧ y ∈ₘ V ∧ embedG ℙ hG x ∈ₘ mkExt ℙ hG τ ∧
      embedG ℙ hG y ∈ₘ mkExt ℙ hG τ ∧ embedG ℙ hG (add x y) ∈ₘ genericSpectrum ℙ hG s := by
  by_contra no
  have back : ∀ x : M, embedG ℙ hG x ∈ₘ mkExt ℙ hG τ → x ∈ₘ V :=
    fun x hx => (embedG_mem_iff ℙ hG).mp (sub _ hx)
  obtain ⟨p,hp,hbad⟩ := bad_name ℙ hG hs τ V ha
    (fun x y hx hy hh => no ⟨x,y,back x hx,back y hy,hx,hy,hh⟩)
  have proj : DefFn2 M (fun x _ => x) := Def3.of_def2_02 Def2.eq
  obtain ⟨q,hq,hout⟩ := bad_name ℙ hG hs τ V proj (fun x _ hx _ => dis _ hx)
  obtain ⟨u,hu,up,uq⟩ := hG.compat hp hq
  obtain ⟨E,he,cover⟩ := candidates ℙ hG τ V u hu sub
  have ev : E ⊆ₘ V := fun x hx => ((he x).mp hx).1
  have eq := candidates_large ℙ hG preserve ev large cover
  have df := (Def2.of_def1_right (Def1.of_def2_right u (def2_ple ℙ))).and
    (defChosen ℙ τ).swap
  obtain ⟨f,hf,good⟩ := CH.select_internal E ℙ.P df (by
    intro x hx
    obtain ⟨_,r,hr,hc⟩ := (he x).mp hx
    exact ⟨r,ple_mem_left ℙ hr,hr,hc⟩)
  obtain ⟨x,hx,y,hy,r,rx,ry,hit⟩ := pair E ev eq f hf (by
    intro x hx
    obtain ⟨hfx,hfu,hc⟩ := good x hx
    exact ⟨hfx,fun h => hout _ (ple_trans ℙ hfu uq) ⟨x,x,ev x hx,ev x hx,hc,hc,h⟩,
      fun h => hbad _ (ple_trans ℙ hfu up) ⟨x,x,ev x hx,ev x hx,hc,hc,h⟩⟩)
  exact hbad r (ple_trans ℙ rx (ple_trans ℙ (good x hx).2.1 up))
    ⟨x,y,ev x hx,ev y hy,forcesMem_le ℙ rx (good x hx).2.2,
      forcesMem_le ℙ ry (good y hy).2.2,hit⟩
#print axioms force_hit
end E949
