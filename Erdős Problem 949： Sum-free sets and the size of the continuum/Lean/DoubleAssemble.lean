import DoubleHeight
import DoubleMark
import DoubleMaximum
import DoubleColor
import DoubleLeaf

open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Forcing
open scoped FirstOrder
namespace E949.Double
open E949.Enc E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
variable {κ E Q L : M} {f enum height closed b low : M → M}
    {R T : M → M → M → Prop} {rank : M → M → M}

theorem assemble (card : IsCardinalM κ) (unc : omegaM M ∈ₘ κ)
    (lim : ∀ μ, μ ∈ₘ κ → IsInfCardinalM μ → succCardM μ ∈ₘ κ)
    (hE : CardLeM κ E)
    (hs : HeightSpec κ height b low)
    (dc : DefFn1 M closed)
    (cc : ∀ r, IsFiniteM r → CardLeM (closed r) (omegaM M))
    (mono : ∀ r t, r ⊆ₘ t → closed r ⊆ₘ closed t)
    (hf : DefFn1 M f) (he : DefFn1 M enum) (hr : Def3 M R) (ht : Def3 M T)
    (hk : DefFn2 M rank)
    (rk : ∀ x, x ∈ₘ κ → ∀ y, y ∈ₘ κ → rank x y ∈ₘ succCardM (omegaM M))
    (hq : CardLeM Q (omegaM M)) (hl : CardLeM L (omegaM M))
    (fin : ∀ x, x ∈ₘ E → IsFiniteM (fstM (f x)))
    (bounded : ∀ x, x ∈ₘ E → fstM (f x) ⊆ₘ κ)
    (graph : ∀ x, x ∈ₘ E → x ∈ₘ finSubM (fstM (f x) ×ₘ Q))
    (bij : ∀ x, x ∈ₘ E → IsBijM (enum (f x)) (length (f x)) (fstM (f x)))
    (pulls : ∀ x, x ∈ₘ E → pullSpec (length (f x)) (enum (f x)) Q (sndM (f x)) ∈ₘ L) :
    Input κ E (fun x => fstM (f x)) mark height closed
      (coarse hf he hr ht defMark Q)
      (fine hf he hr ht defMark hk hs.defHeight (maximum (fun x => fstM (f x)) hs.defHeight) Q)
      Q b low (maximum (fun x => fstM (f x)) hs.defHeight) (exactPalette Q L) (typePalette Q L) := by
  let branch := fun x => fstM (f x)
  have db : DefFn1 M branch := hf.comp defFn1_fstM
  have ord := maxOrd branch hs.defHeight fin
    (fun x hx a ha => hs.heightMem a (bounded x hx a ha))
  refine ⟨card,unc,lim,hE,db,defMark,hs.defHeight,dc,
    defFine hf he hr ht defMark hk hs.defHeight _ (defMax db hs.defHeight) Q,
    fun A _ => defCoarse hf he hr ht defMark Q A,hs.defB,hs.defLow,defMax db hs.defHeight,
    hs.hB,hs.tail,hs.small,hs.high,cc,mono,hq,fin,bounded,graph,
    markSpec (branch := branch) card bounded graph,ord,maxLe branch hs.defHeight,
    exactBound hq hl,?_,typeBound hq hl,?_,?_⟩
  · intro r fr x hx _ _
    have ix : ∀ i, i ∈ₘ length (f x) → (enum (f x) ⬝ₘ i) ∈ₘ κ :=
      fun _ hi => bounded x hx _ (appM_mem (bij x hx).1.1 hi)
    exact exactMap hf he hr ht defMark hk hs.defHeight _ fr (fin x hx)
      (bij x hx) (graph x hx) (pulls x hx)
      (fun i hi => hs.heightMem _ (ix i hi))
      (fun i j hi hj => rk _ (ix i hi) _ (ix j hj)) (ord x hx)
  · intro A r x fa hx _ _ _
    exact typeMap hf he hr ht defMark fa (fin x hx) (bij x hx) (graph x hx) (pulls x hx)
  · intro r x y _ _ _ _ _ _ eq
    exact same hf he hr ht defMark hk hs.defHeight _ eq

#print axioms assemble
end E949.Double
