import Q484.TraceNext.ThetaInstall
import Q484.TraceNext.DirectionGrid
import Q484.TraceNext.InstallNoise
import Q484.TraceNext.Tier
namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 26000000
set_option maxRecDepth 16384
set_option quotPrecheck false

open Q484.MovingCompare

theorem directedInstall {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d r : ℕ} (hk : 0 < k₁) {η E z C₁ z₁ : ℝ}
    (ha₀ : 0 < exponent d k₁) (hη : 0 < η) (hz : 0 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hC : 0 ≤ C₁) (hz₁ : 0 ≤ z₁) (β₀ c : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let R := ⌈R₀⌉₊
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    ∀ J : ℕ, J ≤ jetOrder m →
    let D₁ := ⌊deg i⌋₊
    ∀ {β Ξ G : Type} {J₀ : ℕ} [Fintype β] [DecidableEq β]
    [Group G] [Fintype G] [DecidableEq G]
    {N k : ℕ} [NeZero N] (S : AddSubgroup ((α → Fin d) → ZMod N))
    (s : Ξ → ℤ) (initial : ℝ) (target : Option ℝ),
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let y := (2:ℝ)^(-2*(m:ℝ)^3)
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let δ := x+y
    let bound := (2:ℝ)^(Q*R₁^E)
    let noise := bound*δ+z'
    let tol := noise/2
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
    (hindex : S.index = m)
    (p : ((P₁ → ZMod N) × W₀) × I₁) (j₀ : ↥F₁)
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W₀) × I₁) (((P₁ → ZMod N) × W₀) × I₁) ℂ ⊕ Finset (Fin k))
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ) (H : ℝ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S (deg i) η W)
    (hdist : Metric.infDist (WithLp.toLp 2 (globalFullTransform M₀ h))
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (htarget : ∀ g, ‖globalFullTransform M₀ h g‖ + δ ≤ H)
    (hsmall : H ≤ 2^m)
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
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ (m:ℝ)*(D₁:ℝ)^(2*a₀)*R₀^C₁)
    (hpoly : (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ))
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    (ht : 12 ≤ R₀^z)
    {Cell : Type} (cell : W₀ × I₁ → Cell)
    (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (hmat : (m:ℝ) ≤ (m:ℝ)*(deg i)^(4*a₀) ∧ ∀ l p j, ‖mat l p j‖ ≤ 2^((m:ℝ)*(deg i)^(4*a₀)*R₀^z))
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
    (H₀ : ℕ),
    let total := n*F₁.card
    let steps := gridS k₁ m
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
    (hN : N = m^k₁)
    (hsel : (Fintype.card ↥S₁:ℝ) ≤ R₁^c)
    (hsize : ((2*R^3*F₁.card*(1+n) : ℕ):ℝ) ≤ R₁^16)
    (hpos : 0 < H₀)
    (hcore : Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁)) = H₀)
    (hn : 1 ≤ (F₁.card:ℝ)) (haux : total ≤ auxU k₁ m)
    (hlog : Real.log (H₀:ℝ) ≤ (F₁.card:ℝ) * (β₀ * Real.log R₁))
    (hdim : Fintype.card X = H₀*N^total)
    (hdc : ((N^n:ℕ) : ℝ) ≤ (2:ℝ)^(R₁^(2*z)))
    (hg : ((F₁ᶜ).card:ℝ) ≤ (2:ℝ)^(R₁^(2*z)))
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    AtNode n k₁ r m (deg i) 0 η β₀ E a₀ 1 initial target sample := by
  filter_upwards [thetaInstall (n := d^k₁) (r := r) hm hdeg hr hlg hk ha₀ hη hz hE hC hz₁ β₀ c,
    directionGrid hm hdeg hr hlg k₁ d hη, hm.eventually (eventually_ge_atTop 4),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2),
    hdeg.eventually (eventually_ge_atTop 1)] with i run dir hm₀ hrad hdeg₀
  intro m R₁ R₀ R α a₀ n J hjet D₁ β Ξ G J₀ _ _ _ _ _ N k _ S s initial target P Q x y z'
    δ bound noise tol W₀ S₁ P₁ F₁ I₁ Y₁ T₁ I₂ Ω₂ X Z hindex p j₀ letter M₀ D' hDM h H W hw
    hdist htarget hsmall e hJ₀ B hB hP hR hJ hd budget qG hqG χ hχ
    hdim₀ hsize₀ b₁ H₁ v a hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hv₀ hb ha hX uv ub ua hs hκ
    hH hH' hj hf hB' enum hside hpoly l₀ hsign ht Cell cell mat hdiam hcell hmat hletter
    left right H₀ total steps sample terms corr out input read hcap hterms hlen hcoef hc ho
    hi hZ hN hsel hsize hpos hcore hn haux hlog hdim hdc hg hcorr
  obtain ⟨hx,hz',hQ⟩ := tierBounds (E := E) (R := R₁) (Nat.cast_nonneg m) hdeg₀ ha₀ target
  have hy : 0 ≤ y := by unfold y; positivity
  have hδ : 0 ≤ δ := add_nonneg hx hy
  have hsmall' (j : α → Fin d) : ‖globalFullTransform M₀ h j‖ + x ≤ (2:ℝ)^m :=
    (add_le_add le_rfl (le_add_of_nonneg_right hy)).trans ((htarget j).trans hsmall)
  obtain ⟨n₀,A₀,D₀,hw₀,hw₁,_,hsplit,hfreq,hv,hvol,hcoset,hcard,_,hbudget,a₁,hq₀,u,M,
    hwidth,hlimit,hcost⟩ :=
    dir S enum (WithLp.toLp 2 (globalFullTransform M₀ h)) x hN hindex hw hdist hsmall'
  let q := sideMultiplier (fun j => ‖fun t => A₀ (enum t) j‖) D₁ (2*a₀*k₁) η
  letI : ∀ j, NeZero (N*q j) := fun j => ⟨(Nat.mul_pos (NeZero.pos N) (hq₀ j)).ne'⟩
  let D := S ⧸ ((S ⊓ (ColumnMap N A₀).range).comap S.subtype)
  letI : Fintype D := Fintype.ofFinite D
  let cosets := Equiv.refl D
  have hm₁ : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from le_trans (by decide : 1 ≤ 4) hm₀)
  have ht₀ : 0 ≤ tol := by unfold tol noise bound; positivity
  have hscale := installNoise hm₁ (show 2 ≤ R₁ from hrad) hQ.1 hz hE hx hy hz'
  have hsize' : ((2*R^3*F₁.card*(1+n₀) : ℕ):ℝ) ≤ R₁^16 :=
    (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.add_le_add_left hw₁ 1))).trans hsize
  have node : Node n k₁ r m D₁ η β₀ E Q (stationWeight R₁ initial) x y z' sample := by
    refine run J hjet (D := D) (q := q) S A₀ s ((m:ℝ)*(deg i)^(4*a₀)) Z D₀ hsplit hindex hfreq cosets hq₀ a₁
      (fun _ => u) M hwidth ((2:ℝ)^(-(m:ℝ)^4)) (by positivity) ((2:ℝ)^(m^4))
      (one_le_pow₀ (by norm_num)) (fun _ => hlimit) (⟨(fun _ => 0),p⟩) j₀ letter (fun _ => rfl)
      M₀ D' hDM h H δ hcost htarget hδ e hJ₀ B hB hP hR hJ hd budget qG hqG χ hχ
      hdim₀ hsize₀ hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hv₀ hb ha hX uv ub ua hs hκ hH hH' hj hf
      hB' enum (Fintype.card_fin k₁) rfl hside hpoly le_rfl (by
        have hε : 0 ≤ (2:ℝ)^(-(m:ℝ)^4) := by positivity
        linarith) l₀ hsign ht tol ht₀ hscale cell mat hdiam hcell hmat hletter left right
      Q initial x y z' H₀ sample terms corr out input read hcap hterms hlen hcoef hc ho hi hZ
      hN hv hvol hbudget hsel hsize' hpos hw₀ hw₁ (hcoset cosets) hcore hn haux hlog hdim hQ.1
      hQ.2 rfl ((Nat.cast_le.mpr (hcard cosets)).trans hdc) hg ?_ hcorr
    unfold tol
    exact le_of_eq (add_halves _)
  exact tierAt target sample node

#print axioms directedInstall
end Q484.TraceNext
