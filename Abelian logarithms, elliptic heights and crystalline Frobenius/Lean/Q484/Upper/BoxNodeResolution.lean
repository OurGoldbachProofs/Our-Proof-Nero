import Q484.Upper.BoxNodeFiber
import Q484.Upper.BoxResolution
import Q484.Upper.BoxScaleVary
import Q484.Upper.ResolvedCard
import Q484.Upper.ResolvedScales

namespace Q484.Upper
open Q484.Tensor Q484.Compression Q484.Smooth Q484.Readout Q484.Scales Q484.Criterion Filter
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1100

theorem boxNodeResolution {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    (j d : ℕ) (hj : 2 ≤ j) (C z a₀ : ℝ) (hz : 41 ≤ z) (ha₀ : 0 < a₀) :
    ∀ᶠ i in atTop, ∀ n₀ : ℕ, 0 < n₀ → n₀ ≤ d^j →
    let M := seq i
    let R := smoothR M
    let A := auxU j M
    let N := M^j
    let x := gridY M
    let J := jetOrder M
    let b := d^j
    let β := Fin ⌈X M^3⌉₊
    let k := j*(⌈X M^3⌉₊*d)
    let J₀ := M*⌈R⌉₊^(j+65)
    ∀ {K : Type} [Field K] [NumberField K] {G ι : Type} [Nonempty β]
    [Group G] [Fintype G] [DecidableEq G] [Fintype ι] [NeZero N]
    (Sg : AddSubgroup (ι → ZMod N))
    (A' : Matrix ι (Fin n₀) ℤ) (enum : Fin b ≃ ι)
    (P₀ : (↥(allSelections (Fin j) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P₀)] [DecidableEq (Subtype P₀)]
    (B' : Matrix (Fin n₀) ι ℤ) (hBA : B' * A' = 1) {s : ℕ},
    let d₀ := (Sg ⊔ (ColumnMap N A').range).index
    let P₁ := ↥((fullSelectionIndices (Fin j) (β × Fin d))ᶜ)
    let W₀ := (Fin j × β → JetIndex d J₀)
    let W := (P₁ → ZMod N) × W₀
    let full := collapsedFull P₁ (Fin j → β)
    let X := Subtype P₀ × ((RetainedBox full M J × (Fin j × β → G)) × W₀)
    let Ξ := (Fin s × Bool) × ((Fin j → ℤ) ⊕ Finset (Fin j))
    let v := fun t y => A' (enum y) t
    let Y := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    let V₀ := A*((waveIndices x).card+1)
    ∀ (τ : K →+* ℂ) (tol : ℝ) (Z : Ξ → Matrix X X K)
    (res : BoxResolution (k := k) (m := M) (J := J) (J₀ := J₀) (G := G)
      Sg P₀ τ tol Z A' enum (deg i) a₀ C z R)
    {total r r₁ : ℕ} (T : ℝ) (hr : 0 < r) (hsel : total = b*full.card)
    (hn : j*(3*2^j) ≤ A) (hrT : (r:ℝ) ≤ 2*Real.exp T)
    (hT : Real.exp T ≤ (deg i:ℝ)^(((1/2:ℝ)/4)*(full.card:ℝ)))
    (hprod : (deg i : ℝ)^((1/2:ℝ) + 2*a₀*j*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ))
    (hx : 0 < Fintype.card X) (hx₀ : Fintype.card X ≤ 2^(A/2)),
    let a := uniformActive (N^total) r V₀
    r*V₀^1000 ≤ N^total →
    Fintype.card X = N^total * Fintype.card Y →
    a*r*Fintype.card Y ≤ 2^A →
    r₁ ≤ Fintype.card X/(2*A^500) →
    (((waveIndices x).card*(j*(3*2^j))*(8*A^500) : ℕ):ℝ) ≤ R^3 →
    OrbitFiber (m₂:=M) Z τ (fun t l => (t,l)) Y (Fin a) (Fin r) A r₁ x
      ((2:ℝ)^((M:ℝ)^(10:ℝ))) ((2:ℝ)^((M:ℝ)*R^(3*z+1)))
      ((2:ℝ)^((M:ℝ)*R^(2*(z+1)+1))) (tol+tol) := by
  filter_upwards [boxScaleVary scale j (d^j) (η := 1/2) (by norm_num) C 1 z
    (by linarith) (E := 10) le_rfl, resolvedScales (d := d) scale hj ha₀ C hz 0] with i sc sizes
  intro n₀ hn₀ hdim₀ M R A N x J b β k J₀ K _ _ G ι _ _ _ _ _ _ Sg A' enum P₀ _ _ B' hBA s
  intro d₀ P₁ W₀ W full X Ξ v Y V₀ τ tol Z res total r r₁ T hr hsel hn hrT hT hprod hx hx₀
  intro a hs hx' hsize hr₁ hscale
  let c₀ := Nat.card (Sg ⧸ ((Sg ⊓ (ColumnMap N A').range).comap Sg.subtype))
  have info := resolvedCard (N := N) (n₀ := n₀) (b := b) Sg A' enum B' hBA
  have hcard : c₀ * (d₀ * N^n₀) = N^b := by
    have h : Nat.card (Fin c₀) * (d₀ * N^n₀) = N^b := info.1
    rwa [Nat.card_eq_fintype_card, Fintype.card_fin] at h
  have hnum := sizes (D := Fin c₀) (X := X) n₀ hdim₀ info.2.1 hx₀
  have hM := hnum.1
  have hf := hnum.2.1
  have hX := hnum.2.2.1
  have hk := hnum.2.2.2.2.2.1
  have hA := hnum.2.2.2.2.2.2.1
  have hfu := hnum.2.2.2.2.2.2.2.1
  have hdim := hnum.2.2.2.2.2.2.2.2.1
  have hD := hnum.2.2.2.2.2.2.2.2.2.1
  have hW := hnum.2.2.2.2.2.2.2.2.2.2.1
  have hκ := hnum.2.2.2.2.2.2.2.2.2.2.2.1
  have hB := hnum.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hN := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hf₁ := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hg := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk₁ := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hJ := hnum.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨q,hq₀,u,err,U,V,P,hq,hU,hV,hu,hv,hP,hproper,hscalar,hP',hb,he,ha₁,hb₁,hleft,hsplit,herr⟩ := res
  letI := hq₀
  have hR : 0 < R := smoothR_pos M
  have hsq : M ≤ M^2 := Nat.le_self_pow (by decide) _
  obtain ⟨fee,hbound,hmodel,hcost,hi,htile,hfee⟩ :=
    sc n₀ hn₀ hdim₀ _ Ξ X (Fin c₀) _ W k M J d₀ N full q u U V (2*a₀) v
      hU hV rfl hq hu hk hv hA hfu hdim info.2.2 (by positivity) hprod
      P hP hproper hscalar hD hW hκ (hB U hu) hN hP' hf₁ hg hk₁ hJ hleft
      hf hsq hx hX hb he ha₁ hb₁ T hT
  have floorBound (n : ℕ) (h : (n:ℝ)*R^3 ≤ Fintype.card X) :
      n ≤ ⌊(Fintype.card X:ℝ)/R^3⌋₊ :=
    Nat.le_floor ((le_div_iff₀ (by positivity : 0 < R^3)).mpr h)
  refine boxNodeFiber (U:=A) (r₁:=r₁) (r:=r) (x:=x) (dim:=b) (total:=total)
    u Z τ (fun t l => (t,l)) hr (by positivity) (by positivity) hbound hmodel R T hR
    hcard hsel hA hn hrT htile hs hi hx' hsize hr₁ hscale ?_ ?_
  · intro t l hl
    obtain ⟨L,E,heq,hL,hm,hE⟩ := hsplit t l hl
    refine ⟨L,E,?_,hL.trans (floorBound err herr),hm,hE⟩
    cases l <;> exact heq
  · intro t l _
    exact (hcost (t,l)).trans (floorBound fee hfee)

end Q484.Upper
