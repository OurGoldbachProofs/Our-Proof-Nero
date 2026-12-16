import Q484.TraceNext.Paper
import Q484.TraceNext.PaperSlice
import Q484.TraceNext.LiftLocal
import Q484.TraceNext.LiftConjugate
import Q484.TraceNext.LiftInverse
import Q484.TraceNext.LiftSlack
namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 2600000
set_option maxRecDepth 16384
set_option quotPrecheck false

open Q484.MovingCompare

theorem singleCompression {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k₁ d r : ℕ} (hk : 2 ≤ k₁) (hdim : 0 < d) {η E z c : ℝ}
    (hη : 0 < η) (hz : 41 ≤ z) (hE : 2*(2*(z+1)+1) ≤ E)
    (hc : ((2*(k₁+65):ℕ):ℝ) ≤ c) (hzc : 10*c ≤ z)
    (initial : ℕ → ℝ)
    (hi₀ : ∀ c : ℝ, initial =o[atTop] (fun i => (auxU k₁ (seq i):ℝ)^(-c))) :
    ∃ δ f g : ℕ → ℝ,
      (∀ c : ℝ, 0 < c → δ =o[atTop] (fun i => (auxU k₁ (seq i):ℝ)^(-c))) ∧
      (∀ c : ℝ, 0 < c → f =o[atTop] (fun i => (auxU k₁ (seq i):ℝ)^(-c))) ∧
      Tendsto g atTop atTop ∧
      ∀ (target : Option ℝ) (power : ℕ) (K C : ℝ), 0 ≤ C →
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
    (s : Ξ → ℤ),
    let P := (m:ℝ)*(deg i)^(2*a₀)
    let Q := target.elim (m:ℝ) (fun _ => P)
    let x := target.elim ((2:ℝ)^(-2*P)) (fun t => (2:ℝ)^(-(P*R₁^(max (E+3) t + 2 + 1))))
    let cap := (2:ℝ)^(Q*R₁^z)
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let I₁ := (Fin k → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (Z : Ξ → Matrix X X ℂ)
    (hindex : S.index = m)
    (shift : Ξ → Prop) (reg : Ξ → α × β)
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
    {Cell : Type} (cell : α × β → JetIndex d J₀ × G → Cell)
    (mat : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ)
    (hdiam : ∀ r p q, cell r p = cell r q → ∀ j,
      (singleFreq (qG r) p j - singleFreq (qG r) q j).natAbs ≤ B)
    (hcell : ∀ l i j, mat l i j ≠ 0 → cell (reg l) i = cell (reg l) j)
    (hmat : ∀ l i j, ‖mat l i j‖ ≤ 2^(P*R₁^C))
    (left : ∀ l, shift l →
      let U := simplexSampleU (RingHom.id ℂ) (χ (reg l)) J₀ (M₀ (reg l).1) (qG (reg l))
      let V := simplexSampleD (RingHom.id ℂ) (χ (reg l)) J₀ (D' (reg l).1) (qG (reg l))
      ∃ Z₀ L E₀ : Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ,
      Z l = originalShift T₁ Y₁ (reg l) Z₀ ∧ Z₀ - U * mat l * V = L + E₀ ∧
      (L.rank:ℝ) ≤ K*(R₁^30)⁻¹*Fintype.card (JetIndex d J₀ × G) ∧
      ∀ p j, ‖E₀ p j‖ ≤ (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))))
    (right : ∀ l, ¬ shift l →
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
    (hcorr : ∀ t, ((corr t).rank : ℝ) ≤ initial i * Fintype.card X),
    AtAccuracy (auxU k₁ m) m (δ i) (f i) (g i) P R₁ target sample := by
  have hk₀ : 0 < k₁ := by omega
  have ha₀ : 0 < exponent d k₁ := by unfold exponent; positivity
  have h := floor_scale hm hdeg hr hlg
  obtain ⟨δ,f,g,hδ,hf,hg,run⟩ := uniformCompression hm hdeg hr hlg hk₀ hη ha₀
    (d^k₁) r 0 (passiveBeta k₁ d) E 1 (by linarith only [hz,hE]) zero_le_one initial hi₀
  refine ⟨δ,f,g,hδ,hf,hg,?_⟩
  intro target power K C hC
  filter_upwards [run target, paperInstall (r := r) hm hdeg hr hlg hk hdim hη hz hE hC hc hzc power K,
    paperSlice h hk hdim, liftSlack hm hdeg hr hlg ha₀ hz hE,
    hdeg.eventually (eventually_ge_atTop 1),
    (smooth_top.comp hm).eventually (eventually_ge_atTop 1)] with i compress install dim slack hdg hrad
  intro m R₁ α a₀ n J J₀ N count β k Ξ G _ _ _ _ _ S s P Q x cap
    W₀ P₁ F₁ I₁ Y₁ T₁ X Z hindex shift reg M₀ D' hDM dir W hw hdist hdir hM hD
    e B hB qG hqG χ hχ enum hside l₀ hsign Cell cell mat hdiam hcell hmat left right
    H₀ total steps sample terms corr out input read hterms hlen hcoef hcorr₀ ho hi hZ hcorr
  let eqv := jetBoxEquiv qG hqG e J₀
  let joint := fun l => jointShift eqv (reg l) (mat l)
  let letter := fun l => if shift l then Sum.inl (boxRegister (P₁ → ZMod N) (joint l))
    else Sum.inr (∅ : Finset (Fin k))
  refine compress sample dim.1 dim.2 (install S s (initial i) target Z hindex letter M₀ D' hDM
    dir W hw hdist hdir hM hD e B hB qG hqG χ hχ enum hside l₀ hsign
    (jointCell qG hqG e J₀ cell) joint (jointCell_diameter qG hqG e J₀ cell hdiam)
    (fun l => jointShift_cell eqv (reg l) (mat l) cell (hcell l))
    (fun l => jointShift_bound eqv (reg l) (mat l) (by positivity) (hmat l))
    ?_ ?_ ?_ sample terms corr out input read hterms hlen hcoef hcorr₀ ho hi hZ hcorr)
  · intro l f heq
    by_cases h₁ : shift l
    · simp only [letter, if_pos h₁, Sum.inl.injEq] at heq
      exact heq.symm
    · simp only [letter, if_neg h₁, reduceCtorEq] at heq
  · intro U V l f heq
    have h₁ : shift l := by
      by_contra hn
      simp only [letter, if_neg hn, reduceCtorEq] at heq
    obtain ⟨Z₀,L,E₀,hZ₀,split,rank,err⟩ := left l h₁
    have hq := (tierBounds (E := E) (R := R₁) (Nat.cast_nonneg m) hdg ha₀ target).2.2.1
    have hcap : 1 ≤ cap := Real.one_le_rpow (by norm_num)
      (mul_nonneg ((Nat.cast_nonneg m).trans hq) (Real.rpow_nonneg (zero_le_one.trans hrad) _))
    have small := (show (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))) ≤
        cap^4 * (2:ℝ)^(-(P*R₁^(target.elim 2 (fun t => max (E+3) t + 4)))) from
        le_mul_of_one_le_left (by positivity) (one_le_pow₀ hcap)).trans (slack target)
    refine ⟨originalShift T₁ Y₁ (reg l) L,originalShift T₁ Y₁ (reg l) E₀,?_,
      originalShift_rank T₁ Y₁ (reg l) L rank,
      fun p q => (originalShift_bound T₁ Y₁ (reg l) E₀ (by positivity) err p q).trans small⟩
    let u := fun r : α × β => simplexSampleU (RingHom.id ℂ) (χ r) J₀ (M₀ r.1) (qG r)
    let v := fun r : α × β => simplexSampleD (RingHom.id ℂ) (χ r) J₀ (D' r.1) (qG r)
    have hconj := liftConjugate T₁ Y₁ (reg l) u v (mat l) (fun j _ => liftInverse J₀ M₀ D' hDM qG χ hχ j)
    change Z l - U * registerShift T₁ (registerShift Y₁
      ((jointShift eqv (reg l) (mat l)).submatrix eqv.symm eqv.symm)) * V = _
    rw [jointShift_back, hZ₀]
    exact (congrArg (fun A => originalShift T₁ Y₁ (reg l) Z₀ - A) hconj).trans
      ((originalShift_sub T₁ Y₁ (reg l) _ _).symm.trans
        ((congrArg (originalShift T₁ Y₁ (reg l)) split).trans
          (originalShift_add T₁ Y₁ (reg l) L E₀)))
  · intro l mask heq
    apply right l
    intro hs
    simp only [letter, if_pos hs, reduceCtorEq] at heq

#print axioms singleCompression
end Q484.TraceNext
