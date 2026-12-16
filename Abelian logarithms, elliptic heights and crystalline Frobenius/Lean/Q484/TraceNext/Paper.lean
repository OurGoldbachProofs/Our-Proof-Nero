import Q484.TraceNext.Directed
import Q484.TraceNext.PaperSize
import Q484.TraceNext.PaperCounts
import Q484.TraceNext.PaperState
import Q484.TraceNext.PaperSlack
import Q484.TraceNext.PaperSide
import Q484.TraceNext.PaperWidth
import Q484.TraceNext.BasisFinal
namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 5400000
set_option maxRecDepth 16384
set_option quotPrecheck false

open Q484.MovingCompare

theorem paperInstall {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d r : ℕ} (hk : 2 ≤ k₁) (hdim : 0 < d) {η E z C c : ℝ}
    (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hC : 0 ≤ C) (hc : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z)
    (power : ℕ) (K : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R₁ := smoothR m
    let α := Fin k₁
    let a₀ := exponent d k₁
    let n := d^k₁
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    ∀ {Ξ G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
    (S : AddSubgroup ((α → Fin d) → ZMod N))
    (s : Ξ → ℤ) (initial : ℝ) (target : Option ℝ),
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let z' := target.elim ((2:ℝ)^(-P*R₁)) (fun _ => x)
    let cap := (2:ℝ)^(Q*R₁^z)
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
    (letter : Ξ → Matrix (((P₁ → ZMod N) × W₀) × I₁) (((P₁ → ZMod N) × W₀) × I₁) ℂ ⊕ Finset (Fin k))
    (M₀ D' : α → Matrix (Fin d) (Fin d) ℂ)
    (hDM : ∀ t, D' t * M₀ t = 1) (h : (α → Fin d) → ℂ)
    (W : Submodule ℚ ((α → Fin d) → ℚ)) (hw : satisfies S (deg i) η W)
    (hdist : Metric.infDist (WithLp.toLp 2 (globalFullTransform M₀ h))
      (complexSpace W : Set (EuclideanSpace ℂ (α → Fin d))) ≤ x)
    (hdir : ∀ g, ‖h g‖ ≤ (m:ℝ)^power)
    (hM : ∀ t j l, ‖M₀ t j l‖ ≤ (m:ℝ)^power)
    (hD : ∀ t j l, ‖D' t j l‖ ≤ (m:ℝ)^power)
    (e : Fin k ≃ α × β × Fin d) (B : ℕ) (hB : 1 ≤ B)
    (qG : α × β → G → Fin d → ZMod N) (hqG : ∀ r, Function.Bijective (qG r))
    (χ : α × β → G → G →* ℂˣ) (hχ : ∀ r, Function.Injective (χ r))
    (enum : Fin n ≃ (α → Fin d))
    (hside : (B:ℝ) ≤ P*R₁^C)
    (l₀ : Ξ) (hsign : ∀ l, (s l).natAbs ≤ 1)
    {Cell : Type} (cell : W₀ × I₁ → Cell)
    (mat : Ξ → Matrix (W₀ × I₁) (W₀ × I₁) ℂ)
    (hdiam : ∀ p q, cell p = cell q → ∀ j,
      (jetFrequency e p j - jetFrequency e q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell i = cell j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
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
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card X ∧ ∀ i j, ‖E₀ i j‖ ≤ z'/2)
    (right : ∀ l mask, letter l = Sum.inr mask →
      let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
      Z l = globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
        (fun i j => (s l : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ s l) qG x.val)),
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let total := n*F₁.card
    let steps := gridS k₁ m
    ∀ (sample : SliceArray H₀ total N steps ℂ)
    (terms : Fin (total*steps) × Bool → List (ℂ × List Ξ))
    (corr : Fin (total*steps) × Bool → Matrix X X ℂ)
    (out : Matrix (sliceEndpoint H₀ total N steps) X ℂ)
    (input : Matrix X (sliceEndpoint H₀ total N steps) ℂ)
    (read : sample = sliceMatrix (fun t => station Z (terms t) + corr t) word out input)
    (hterms : ∀ t, ((terms t).length : ℝ) ≤ 3 * R₁)
    (hlen : ∀ t, ∀ w ∈ terms t, w.2.length ≤ r)
    (hcoef : ∀ t, ∀ w ∈ terms t, ‖w.1‖ ≤ cap)
    (hc : ∀ t x y, ‖corr t x y‖ ≤ cap)
    (ho : ∀ x y, ‖out x y‖ ≤ cap) (hi : ∀ x y, ‖input x y‖ ≤ cap)
    (hZ : ∀ l x y, ‖Z l x y‖ ≤ cap)
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial * Fintype.card X),
    AtNode n k₁ r m (deg i) 0 η (passiveBeta k₁ d) E a₀ 1 initial target sample := by

  have hk₀ : 0 < k₁ := by omega
  have ha₀ : 0 < exponent d k₁ := by unfold exponent; positivity
  have h := floor_scale hm hdeg hr hlg
  have hc₁ : 1 ≤ c := (by exact_mod_cast (by omega : 1 ≤ 2*(k₁+65)) : (1:ℝ) ≤ ((2*(k₁+65):ℕ):ℝ)).trans hc
  filter_upwards [directedInstall (r := r) hm hdeg hr hlg hk₀ ha₀ hη (by linarith : 0 ≤ z) hE
      (by linarith : 0 ≤ C+1) (by norm_num : (0:ℝ) ≤ 1) (passiveBeta k₁ d) z,
    paperWidth h hk hdim, paperCounts h k₁ hdim, paperSize hm hdeg hr hlg hk₀ ha₀ C z hz,
    outer_dimensions h hk hdim, paperState h hk hdim hc₁,
    basisFinal hm hdeg hr hlg k₁ d power hc hzc, paperSlack hm hdeg ha₀ hz hE,
    wideBound hm hdeg hr hlg ha₀ C, paperRankCost (smooth_top.comp hm) K,
    (smooth_top.comp hm).eventually (eventually_ge_atTop 2),
    (smooth_top.comp hm).eventually (eventually_ge_atTop ((2:ℝ)^(2*exponent d k₁))),
    hdeg.eventually (eventually_ge_atTop 2)] with i run width counts size dims state basis slack
      wide rankCost hrad hrad' hdg
  intro m R₁ α a₀ n J J₀ N count β k Ξ G _ _ _ _ _ S s initial target P Q x z' cap
    W₀ P₁ F₁ I₁ Y₁ T₁ X Z hindex letter M₀ D' hDM dir W hw hdist hdir hM hD
    e B hB qG hqG χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat hletter left right
    H₀ total steps sample terms corr out input read hterms hlen hcoef hcorr₀ ho hi hZ hcorr
  let Ω₂ := T₁ × Y₁ × (α × β → JetIndex d J₀ × G)
  have hR : 2 ≤ R₁ := hrad
  have hR' : 1 ≤ R₁ := by linarith only [hR]
  have grouphJ := width
  have hRp := grouphJ.1
  have hJ := grouphJ.2.1
  have hproper := grouphJ.2.2.1
  have hbudget := grouphJ.2.2.2.1
  have hsize₀ := grouphJ.2.2.2.2.1
  have hsize := grouphJ.2.2.2.2.2
  have grouphκ := counts z (by linarith only [hz])
  have hs := grouphκ.1
  have hκ := grouphκ.2.1
  have hsel := grouphκ.2.2.1
  have hg := grouphκ.2.2.2.1
  have hf := grouphκ.2.2.2.2.1
  have hdc := grouphκ.2.2.2.2.2
  have grouphj := size
  have hj := grouphj.2.1
  have hpoly := grouphj.2.2.1
  have ht := grouphj.2.2.2.1
  have hR₀ := grouphj.2.2.2.2.1
  have hB' := grouphj.2.2.2.2.2
  have grouphcore := dims S qG hindex hqG
  have hpos := grouphcore.1
  have hcore := grouphcore.2.1
  have hn := grouphcore.2.2.1
  have haux := grouphcore.2.2.2.1
  have hlog := grouphcore.2.2.2.2.1
  have hdim' := grouphcore.2.2.2.2.2
  have hstate := state S qG hindex hqG
  have hjet : J ≤ J₀ := (paper_jet_orders m k₁ hR').1
  have hJ₀ : 0 < J₀ := hJ.trans_le hjet
  have hΩ : Fintype.card Ω₂ = Fintype.card X :=
    basisCard (T := T₁) (Y := Y₁) (I := α × β) (G := G) (J := JetIndex d J₀)
  have grouphbound := slack target
  have hδ := grouphbound.1
  have hbound := grouphbound.2.1
  have htol := grouphbound.2.2
  obtain ⟨hb₁,hH₁,hH,hsmall,hH',hv₀,hr₁,hP,htarget,hv₁,ha₁,hb,ub⟩ :=
    basis dir hdir J (Fintype.card Ω₂) _ M₀ D' hjet (by rw [hΩ]; exact hstate) hδ hM hD
  have hcap : (Fintype.card X:ℝ) ≤ cap := by
    have hq := (tierBounds (E := E) (R := R₁) (Nat.cast_nonneg m)
      (show 1 ≤ deg i by linarith only [hdg]) ha₀ target).2.2.1
    exact hstate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul hq (Real.rpow_le_rpow_of_exponent_le hR' (by linarith only [hc₁,hzc]))
        (by positivity) ((Nat.cast_nonneg _).trans hq)))
  have hX : (Fintype.card X:ℝ) ≤ (2:ℝ)^((m:ℝ)*(2*R₁)^z) :=
    hstate.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hR'
        (by linarith only [hc₁,hzc] : c ≤ z)).trans
        (Real.rpow_le_rpow (by linarith only [hR]) (by linarith only [hR]) (by linarith only [hz])))
        (Nat.cast_nonneg m)))
  have hj₀ : Nonempty ↥F₁ := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe]
    exact Nat.cast_pos.mp (lt_of_lt_of_le zero_lt_one hn))
  have hp : Nonempty (((P₁ → ZMod N) × W₀) × I₁) := by
    have hne := Fintype.card_pos_iff.mp hpos
    exact ⟨hne.some.2⟩
  have hcap' : cap ≤ (2:ℝ)^(Q*R₁^E) := by
    have hq := (tierBounds (E := E) (R := R₁) (Nat.cast_nonneg m)
      (show 1 ≤ deg i by linarith only [hdg]) ha₀ target).2.2.1
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR'
        (by linarith only [hE,hz])) ((Nat.cast_nonneg m).trans hq))
  refine run (β := β) (N := N) (k := k) (J₀ := J₀) J hjet S s initial target Z hindex hp.some hj₀.some letter M₀ D' hDM dir _ W hw
    hdist htarget hsmall e hJ₀ B hB hP hRp hJ hproper hbudget qG hqG χ hχ hdim hsize₀
    hb₁ hM hD hH₁ hr₁ hv₁ ha₁ hR₀ hv₀ hb hv₀ hX le_rfl ub le_rfl hs hκ hH hH' hj hf ?_
    enum ?_ hpoly l₀ hsign ht cell mat hdiam hcell ?_ hletter ?_ right H₀ sample terms
    corr out input read (hcap.trans hcap') hterms hlen (fun t w h => (hcoef t w h).trans hcap')
    (fun t j l => (hcorr₀ t j l).trans hcap') (fun j l => (ho j l).trans hcap')
    (fun j l => (hi j l).trans hcap') (fun l j p => (hZ l j p).trans hbound)
    rfl hsel hsize hpos hcore hn haux hlog hdim' hdc hg hcorr
  · rw [Fintype.card_fin]
    exact hB' B hside
  · change (2:ℝ)^(2*a₀) ≤ R₁ at hrad'
    exact hside.trans (paperSide m hR hdg ha₀.le hC (by linarith only [hR,hrad']))
  · refine ⟨wide.1,fun l j p => (hmat l j p).trans (Real.rpow_le_rpow_of_exponent_le
      (by norm_num) (wide.2.trans ?_))⟩
    exact le_mul_of_one_le_right (by positivity)
      (Real.one_le_rpow (by linarith only [hR]) (by linarith only [hz]))
  · intro U V l f heq
    obtain ⟨L,T,h₁,h₂,h₃⟩ := left l f heq
    exact ⟨L,T,h₁,rankCost h₂,fun j l => (h₃ j l).trans htol⟩

#print axioms paperInstall
end Q484.TraceNext
