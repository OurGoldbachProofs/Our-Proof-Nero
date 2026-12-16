import Q484.TraceNext.ThetaBoxes
import Q484.TraceNext.InstallScale
import Q484.TraceNext.InstallGain

namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 26000000
set_option maxRecDepth 16384
set_option quotPrecheck false

theorem thetaInstall {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ n r : ℕ} (hk : 0 < k₁) {a₀ η E z C₁ z₁ : ℝ}
    (ha₀ : 0 < a₀) (hη : 0 < η) (hz : 0 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hC : 0 ≤ C₁) (hz₁ : 0 ≤ z₁) (β₀ c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let R := ⌈R₀⌉₊
    ∀ J : ℕ, J ≤ jetOrder m →
    let D₁ := ⌊deg i⌋₊
    ∀ {α β Ξ D G : Type} {d J₀ : ℕ} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [DecidableEq (α → β)]
    [Fintype D] [DecidableEq D]
    [Group G] [Fintype G] [DecidableEq G]
    {N n₀ k : ℕ} [NeZero N] {q : Fin n₀ → ℕ} [∀ i, NeZero (N * q i)]
    (S : AddSubgroup ((α → (Fin d)) → ZMod N))
    (A₀ : Matrix (α → (Fin d)) (Fin n₀) ℤ) (s : Ξ → ℤ) (Pwide : ℝ),
    let W₀ := (α × β → JetIndex d J₀)
    let S₁ := allSelections α (β × Fin d)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let I₂ := (α × β → JetIndex d J₀ × G)
    let Ω₂ := T₁ × Y₁ × I₂
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (Z : Ξ → Matrix X X ℂ)
    (D₀ : Matrix (Fin n₀) (α → (Fin d)) ℤ) {b : ℕ}
    (hsplit : Function.LeftInverse (ColumnMap N D₀) (ColumnMap N A₀))
    (hindex : S.index = m) (hfreq : FrequencyBudget S (ColumnMap N A₀).range b)

    (cosets : (S ⧸ ((S ⊓ (ColumnMap N A₀).range).comap S.subtype)) ≃ D)
    (hq₀ : ∀ i, 0 < q i)
    (a₁ : Fin n₀) (u : ↥F₁ → Fin n₀ → ℂ) (M : ℕ)
    (hw : ∀ i, (if i = a₁ then tileRows (S ⊔ (ColumnMap N A₀).range).index (∏ j, q j) else 1) * (N * q i) ≤ M)
    (ε : ℝ) (hε : 0 < ε) (L : ℝ) (hL : 1 ≤ L)
    (hlimit : ∀ j, ∀ x ∈ gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁,
      ‖gridLabelB F₁ u j x‖ + ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(x i : ℂ)‖ ≤ L)
    (p₀ : (↥F₁ → D) × (((P₁ → ZMod N) × W₀) × (Fin k → Fin N))) (j₀ : ↥F₁)
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W₀) × I₁) (((P₁ → ZMod N) × W₀) × I₁) ℂ ⊕ Finset (Fin k))
    (hu : ∀ j, u j = u j₀)
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ) (H δ : ℝ)
    (hcost : ∀ g, ‖globalFullTransform M₀ h g - ∑ i, (A₀ g i : ℂ) * u j₀ i‖ +
      ((gridFrequencySet N (S ⊔ (ColumnMap N A₀).range).index q a₁).card : ℝ)^2 *
        (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin n₀) * ∑ i, ‖(A₀ g i : ℂ)‖ ≤ δ)
    (htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H)
    (hδ : 0 ≤ δ)
    (e : Fin k ≃ α × β × Fin d) (hJ₀ : 0 < J₀) (B : ℕ) (hB : 1 ≤ B)
    (hP : ((N:ℝ)*J₀)^Fintype.card α ≤ (2:ℝ)^(R₀^z))
    (hR : 2 ≤ R) (hJ : 0 < J) (hd : 0 < (F₁ᶜ).card)
    (budget : R ^ 18 * ((F₁ᶜ).card * (Fintype.card β ^ Fintype.card α * m)) ≤ J)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (hdim₀ : 0 < d)
    (hsize₀ : 4*R^3*Fintype.card (α × β)*d*(J+(F₁).card*(m-1)) ≤ J₀)
    {b₁ H₁ v a : ℝ} (hb₁ : 1 ≤ b₁) (hM : ∀ t i j, ‖M₀ t i j‖ ≤ b₁)
    (hD : ∀ t i j, ‖D' t i j‖ ≤ b₁) (hH₁ : 0 ≤ H₁)
    (hr₁ : 1 + d * (b₁ * (N + (N : ℝ) * J₀)) ≤ Real.exp H₁)
    (hv₁ : (Fintype.card Ω₂:ℝ) *
      (Real.exp (J₀ * H₁) ^ Fintype.card (α × β) * globalProperEntryBound α β d m J b₁) ≤ v)
    (ha₁ : (Fintype.card Ω₂:ℝ) *
      (globalProperEntryBound α β d m J b₁ * simplexLoss d J₀ b₁ ^ Fintype.card (α × β)) ≤ a)
    (hR₀ : 12 ≤ R₀) (hv₀ : 0 ≤ v) (hb : 0 ≤ (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H)) (ha : 0 ≤ a)
    (hX : (Fintype.card X : ℝ) ≤ 2^((m:ℝ)*R₀^z))
    (uv : v ≤ 2^((m:ℝ)*R₀^z)) (ub : (cornerEntryBound α β (Fin d) m J ((N:ℝ)*J₀) H) ≤ 2^((m:ℝ)*R₀^z)) (ua : a ≤ 2^((m:ℝ)*R₀^z))
    (hs : (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z))
    (hκ : (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z))
    (hH : 1 ≤ H) (hH' : H ≤ 2^(R₀^z))
    (hj : (J:ℝ) ≤ m*R₀^z) (hf : ((F₁).card:ℝ) ≤ R₀^z)

    (hB' : ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z))
    (enum : Fin n ≃ (α → (Fin d))) (hα : Fintype.card α = k₁)
    (hq : q = sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η)
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (hl : L ≤ 2^(m^4)) (he : (2:ℝ)^(-(m:ℝ)^4)/3 ≤ ε)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (ht : 12 ≤ R₀^z)
    (tol : ℝ) (htol : 0 ≤ tol) (hscale : (2:ℝ)^((m:ℝ)*R₀^(2*z+2)) * δ ≤
      tol)
    {Cell : Type} (cell : W₀ × I₁ → Cell)
    (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (hmat : (m:ℝ) ≤ Pwide ∧ ∀ l i j, ‖mat l i j‖ ≤ 2^(Pwide*R₀^z))
    (hletter : ∀ l f, letter l = Sum.inl f → f = boxRegister (P₁ → ZMod N) (mat l))
    (left :
      let U := globalBlocksC Y₁ (multiJointC T₁ (fun r : α × β =>
        simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)))
      let V₀ := globalBlocksD Y₁ (multiJointD T₁ (fun r : α × β =>
        simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)))
      ∀ l f, letter l = Sum.inl f →
      let g := (jetBoxEquiv qG hqG e J₀).symm
      ∃ L E₀ : Matrix X X ℂ, Z l - U * registerShift T₁
        (registerShift Y₁ ((mat l).submatrix g g)) * V₀ = L + E₀ ∧
      2 * R^3 * L.rank ≤ Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ tol)
    (right : ∀ l mask, letter l = Sum.inr mask →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val))
    (Q initial x y z' : ℝ) (H₀ : ℕ),
    let bound := (2:ℝ)^(Q*R₁^E)
    let noise := bound*(x+y)+z'
    let total := n*F₁.card
    let steps := gridS k₁ m
    let vol := (S ⊔ (ColumnMap N A₀).range).index
    let basis := fun j t => A₀ (enum t) j
    ∀ (sample : SliceArray H₀ total N steps ℂ)
    (terms : Fin (total*steps) × Bool → List (ℂ × List Ξ))
    (corr : Fin (total*steps) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H₀ total N steps) X ℂ)
    (input : Matrix X (sliceEndpoint H₀ total N steps) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (hcap : (Fintype.card X : ℝ) ≤ bound)
    (hterms : ∀ t, ((terms t).length : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hcoef : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ bound)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ bound)
    (ho : ∀ x y, ‖out x y‖ ≤ bound) (hi : ∀ x y, ‖input x y‖ ≤ bound)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ bound-noise)
    (hN : N = m^k₁) (hv : ∀ j, basis j ≠ 0) (hvol : 0 < vol)
    (hbudget : (D₁:ℝ)^(η + 2*a₀*k₁*(n₀:ℝ)) * (∏ j, ‖basis j‖) ≤ (vol:ℝ))
    (hsel : (Fintype.card ↥S₁:ℝ) ≤ R₁^c)
    (hsize : ((2*R^3*F₁.card*(1+n₀) : ℕ):ℝ) ≤ R₁^16)
    (hpos : 0 < H₀) (hw₀ : 0 < n₀) (hw₁ : n₀ ≤ n)
    (hcoset : Fintype.card D * N^n₀ * vol = N^n)
    (hcore : Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁)) = H₀)
    (hn : 1 ≤ (F₁.card:ℝ)) (haux : total ≤ auxU k₁ m)
    (hlog : Real.log (H₀:ℝ) ≤ (F₁.card:ℝ) * (β₀ * Real.log R₁))
    (hdim : Fintype.card X = H₀*N^total)
    (hQ : (m:ℝ) ≤ Q) (hQ' : Q ≤ (m:ℝ)*(deg i)^(2*a₀)) (hwide : Pwide = (m:ℝ)*(deg i)^(4*a₀))
    (hdc : (Fintype.card D : ℝ) ≤ (2:ℝ)^(R₁^(2*z)))
    (hg : ((F₁ᶜ).card:ℝ) ≤ (2:ℝ)^(R₁^(2*z)))
    (hnoise : tol+tol ≤ noise)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    Node n k₁ r m D₁ η β₀ E Q (stationWeight R₁ initial) x y z' sample := by
  filter_upwards [installScale (b₀ := n) (r := r) hm hdeg hr hlg hk ha₀ hη hz hE β₀
    (2*C₁) c (2*z₁) 1, installLengths hm hdeg hr hlg k₁ a₀ hC,
    hm.eventually (eventually_ge_atTop 4),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2)] with i run lengths hm₀ hrad
  intro m R₁ R₀ R J hjet D₁ α β Ξ D G d J₀ _ _ _ _ _ _ _ _ _ _ N n₀ k _ q _
    S A₀ s Pwide W₀ S₁ P₁ F₁ I₁ Y₁ T₁ I₂ Ω₂ X
    Z D₀ b hsplit hindex hfreq cosets hq₀ a₁ u M hw ε hε L hL hlimit p₀ j₀ letter
    hu M₀ D' hDM h H δ hcost htarget hδ e hJ₀ B hB hP hR hJ hd budget qG hqG χ hχ
    hdim₀ hsize₀ b₁ H₁ v a hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hv₀ hb ha hX uv ub ua hs hκ
    hH hH' hj hf hB' enum hα hq hside hpoly hl he l₀ hsign ht tol htol hscale Cell
    cell mat hdiam hcell hmat hletter left right
    Q initial x y z' H₀ bound noise total steps vol basis sample terms corr out input read
    hcap hterms hlen hcoef hc ho hi hZ hN hv hvol hbudget hsel hsize hpos hw₀ hw₁ hcoset
    hcore hn haux hlog hdim hQ hQ' hwide hdc hg hnoise hcorr
  obtain ⟨q',hq',w,err,lens,widths,P,heq,hx,hΔ,hℓ,hw',hp,hp',hsc,hP',hL',hε',ha',hb',hspl,hcnt,hall⟩ :=
    thetaBoxes S A₀ s Z D₀ hsplit hindex hfreq cosets hq₀ a₁ u M hw ε hε L hL hlimit p₀ j₀
      letter hu M₀ D' hDM h H δ hcost htarget hδ e hJ₀ B hB hP R hR hJ hd budget qG hqG χ hχ
      hdim₀ hsize₀ hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hz hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf
      hB' enum hα a₀ C₁ η z₁ hq hside hm₀ hpoly hl he l₀ hsign (Nat.le_ceil R₀) ht tol
      htol hscale cell mat hdiam hcell hmat hletter left right
  letI := hq'
  obtain ⟨hrz,hrc,hrz₁,hgain⟩ := installGain (show 2 ≤ R₁ from hrad) hz hC hz₁
    ((Nat.cast_nonneg m).trans hmat.1)
  refine run J hJ hjet w Q Pwide initial x y z' sample Z terms corr out input read err P hcap hterms hlen
    hcoef hc ho hi hZ lens widths basis hx hΔ hN heq hv hvol hbudget ?_ hsel hw' hsize hcnt
    hpos hw₀ hw₁ hcoset hcore hn haux hlog hdim hQ hQ' hwide hp ?_ (lengths lens hℓ)
    hdc ?_ hg hf (fun ξ L hξ j l => hgain _ (hall ξ L hξ j l)) hp' hsc hX hpoly hL' hε' ha' hb'
    ?_ hcorr
  · exact fun t => (hℓ t).trans (mul_le_mul_of_nonneg_left hrc (by positivity))
  · exact hP'.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrz₁)
  · exact hκ.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hrz)
  · intro l
    obtain ⟨L',T,h₁,h₂,h₃,h₄⟩ := hspl l
    exact ⟨L',T,h₁,h₂,h₃,fun j p => (h₄ j p).trans hnoise⟩

#print axioms thetaInstall
end Q484.TraceNext
