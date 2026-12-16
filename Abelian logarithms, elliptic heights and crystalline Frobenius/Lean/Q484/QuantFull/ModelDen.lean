import Q484.PositiveSection.MovingBlocksBounds
import Q484.PositiveSection.MovingDirection
import Q484.CompareFull.ModelDegree

namespace Q484.QuantTheta
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.CompareFull Q484.PositiveSection MvPolynomial
open scoped Classical NumberField
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem modelRight_den {k d N : ℕ} [NeZero N] {β G K : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (hχ : ∀ r, Function.Injective (χ r)) (hζ : ζ^N = 1) (t : UnitSign) :
    let T := J + full.card*(m-1)
    let den := Fintype.card (Fin k × β → G) * T.factorial
    ∀ a b l, IdealClears (Ideal.span {((den : ℕ) : 𝓞 K)})
      ((modelReplacement P full m J J₀ (fun _ _ => 0) X χ ζ q (.inr t) a b).coeff l) := by
  intro T den
  let x : (Fin k → Fin d) → MvPolynomial (Fin k → Fin d) K := X
  have hw := movingDirectionEntry β x (fun p => ∀ l, p.coeff l = 0 ∨ p.coeff l = 1)
    (by simp) (by intro l; rw [coeff_one]; split <;> simp)
    (by intro i l; unfold x; rw [coeff_X]; split <;> simp)
  have ht : t.val = 1 ∨ t.val = -1 := by have := t.property; omega
  have h := movingBlocksBounds P full m J J₀ (fun a : UnitSign => a.val)
    (movingDirection β x) χ ζ q t ht 1 1 1 zero_le_one
    (by intro i j l; rcases hw i j l with he|he <;> simp [he])
    (modelDirection_degree x (D:=1) (by intro i; simp [x]))
    (by intro τ i j l; rcases hw i j l with he|he <;> simp [he]) hχ hζ
  simpa only [modelReplacement,Sum.elim_inr,x,den,T,one_pow,one_mul] using h.1

theorem local_clear_bound {K F : Type} [Field K] [NumberField K] [NormedField F]
    (ρ : K →+* F) (hint : ∀ a : 𝓞 K, ‖ρ (algebraMap (𝓞 K) K a)‖ ≤ 1)
    {n : ℕ} {a : K} (h : IdealClears (Ideal.span {(n : 𝓞 K)}) a)
    (hn : 0 < ‖(n : F)‖) : ‖ρ a‖ ≤ ‖(n : F)‖⁻¹ := by
  obtain ⟨b,hb⟩ := h (n : 𝓞 K) (Ideal.subset_span (Set.mem_singleton _))
  have hi := hint b
  rw [← hb,map_mul,map_natCast,map_natCast,norm_mul] at hi
  rw [← one_div,le_div_iff₀ hn,mul_comm]
  exact hi

#print axioms modelRight_den
#print axioms local_clear_bound
end Q484.QuantTheta

