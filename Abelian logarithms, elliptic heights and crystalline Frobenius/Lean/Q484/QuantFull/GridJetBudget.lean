import Q484.QuantFull.GridJetSize
import Q484.QuantFull.GridJetDen
import Q484.QuantFull.GridAnchorSize
import Q484.QuantFull.VariableBudget
import Q484.CompareFull.MovingHeight
namespace Q484.QuantTheta
open Q484.General Q484.CompareFull Q484.Corners Q484.Quant Q484.Readout Q484.Main Q484.MovingCompare
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical NumberField
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
set_option synthInstance.maxSize 8192

theorem gridJetBudget {ι L : Type} [Fintype ι] [DecidableEq ι]
    [NormedField L] [CharZero L] {r t : ℕ} {E : ℝ} {z : ι → L}
    (x : QuantitativeInput r t E z) (D₀ : ℕ) {M D : ℕ → ℕ} (scale : PaperScale M D)
    {d : ℕ} (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d)
    (u : ℝ) (hu : 45 ≤ u) :
    let k := Fintype.card ι * r
    ∀ᶠ i in atTop,
    let m := M i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    ∀ (n : ℕ) (_hH : coeffHeight (x.f n) ≤ (m:ℝ)) (e : Fin d ≃ Letter ι)
    (w : ι → ℤ) (_hw : ∀ a, (w a).natAbs ≤ m^D₀)
    (B : Type) [Field B] [CharZero B] [NeZero N] [Nonempty β] {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] [Algebra B K] (σ₀ : K →+* ℂ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (q : Fin k × β → G → Fin d → ZMod N) (hq : ∀ r, Function.Bijective (q r))
    (χ : Fin k × β → G → G →* Kˣ) (hχ : ∀ r, Function.Injective (χ r))
    (ζ : K) (hroot : ζ ^ N = 1)
    (left : Fin k × β → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (Q : ℝ) (hQ : (m:ℝ) ≤ Q) (den : Ideal (𝓞 K)) (hne : den ≠ ⊥)
    (hlog : normalizedLogNorm den ≤ Q*R^u*Real.log 2)
    (hden : ∀ r w i j, IdealClears den (left r w i j))
    (hsize : ∀ r w (τ : K →+* ℂ) i j, ‖τ (left r w i j)‖ ≤ (2:ℝ)^(Q*R^u)),
    let h := fun j => MvPolynomial.eval (fun a => (w a : K))
      (MvPolynomial.map (algebraMap B K) (gridJets B x n e j))
    let v := movingDirection β h
    let P := allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))
    let T₁ := RetainedBox full m J
    let right := jetRight χ q full J J₀ v ζ P m
    let single := singleLetters T₁ (Subtype P) left right
    ∃ den' : Ideal (𝓞 K), den' ≠ ⊥ ∧
      normalizedLogNorm den' ≤ Q*R^(u+1)*Real.log 2 ∧
      (∀ a i j, IdealClears den' (single a i j)) ∧
      (∀ a (τ : K →+* ℂ) i j, ‖τ (single a i j)‖ ≤ (2:ℝ)^(Q*R^(u+1))) := by
  intro k
  obtain ⟨b,hb⟩ := gridJetSize (d:=d) x D₀
  obtain ⟨c,hc⟩ := gridAnchorSize x
  filter_upwards [variableBudget scale hk hdim c b u hu, scale.m_top.eventually hb,
    scale.m_top.eventually hc, scale.m_top.eventually (eventually_ge_atTop 1)] with i cost size height hm
  intro m N β R J₀ J P₁ full n hH e w hw B _ _ nz nb G K _ _ _ _ _ _ σ₀ S q hq χ hχ ζ hroot
    left Q hQ den hne hlog hden hsize h v P T₁ right single
  obtain ⟨hpos,hint⟩ := gridJetDen B K x n e
  have h1 : 1 ≤ (m:ℝ)^b := one_le_pow₀ (by exact_mod_cast hm)
  obtain ⟨_,hdv,hall⟩ := movingHeight β σ₀ h (fun j => σ₀ (h j)) (fun _ => rfl)
    h1 (hint w) (fun ψ => size n hH B K e ψ w hw)
  exact cost _ hpos (height n hH) S q hq χ hχ ζ hroot v (zero_le_one.trans h1)
    (by rw [Real.rpow_natCast]) hdv hall left Q hQ den hne hlog hden hsize

#print axioms gridJetBudget
end Q484.QuantTheta


