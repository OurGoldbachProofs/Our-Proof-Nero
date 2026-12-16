import Q473Plus.Lie.RawOps
import Q473Plus.Lie.MonicSyntax
import Q473Plus.Lie.ChartCheck
namespace Q473Plus.Lie.Greenberg.RawOps
open Polynomial

abbrev Packet (U V : Type) (n m : ℕ) :=
  U × List U × (Fin n → V) × (Fin m → Expression V)

variable {A U V : Type} [CommRing A] [Nontrivial A] [DecidableEq A] [DecidableEq A[X]]
    {n m : ℕ}

noncomputable def packet (e : U → A) (g : V → A[X]) (d : Packet U V n m) :
    ChartCode A (Fin n) (Fin m) :=
  (MonicSyntax.poly (e d.1 :: d.2.1.map e),g ∘ d.2.2.1,expr g ∘ d.2.2.2)

theorem packet_lift {e : U → A} {g : V → A[X]} (he : Function.Surjective e)
    (hg : Function.Surjective g) (a : Fin m → Option (Fin n) → Option (Fin n) → A)
    (F : Finset A) (q : A) (d : ChartCode A (Fin n) (Fin m)) (hd : chartTest a F q d = true) :
    ∃ u, packet e g u = d := by
  rcases d with ⟨M,w,c⟩
  rw [chartTest_iff] at hd
  obtain ⟨x,l,hl⟩ := (MonicSyntax.iff_monic M).mpr ⟨hd.1,hd.2.1⟩
  choose r hr using he
  choose s hs using (show Function.Surjective g from hg)
  choose t ht using expr_onto hg
  refine ⟨(r x,l.map r,s ∘ w,t ∘ c),?_⟩
  have h1 : e ∘ r = id := funext hr
  have h2 : g ∘ (s ∘ w) = w := funext fun i => hs _
  have h3 : expr g ∘ (t ∘ c) = c := funext fun i => ht _
  simp only [packet,hr,List.map_map,h1,List.map_id,hl,h2,h3]

def makeMonic (o : RawOps V) (x : V) (lift : U → V) (l : List U) :=
  MonicSyntax.horner o.zero (o.nat 1) x o.add o.mul lift l

theorem makeMonic_spec {e : U → A} {g : V → A[X]} {o : RawOps V}
    (h : o.Models g) {x : V} (hx : g x = X) {lift : U → V}
    (hc : ∀ a, g (lift a) = C (e a)) (l : List U) :
    g (o.makeMonic x lift l) = MonicSyntax.poly (l.map e) := by
  induction l with
  | nil => simp [makeMonic,MonicSyntax.poly,MonicSyntax.horner,h.add,h.zero,h.nat]
  | cons a l ih =>
    unfold makeMonic at ih ⊢
    unfold MonicSyntax.poly at ih ⊢
    rw [MonicSyntax.horner,h.add,h.mul,hc,hx,ih,List.map_cons,MonicSyntax.horner]

theorem lifted_inputs {e : U → A} {g : V → A[X]} {lift : U → V}
    (hc : ∀ a, g (lift a) = C (e a)) (F : List U) (M : V) :
    inputs g (M :: F.map lift) = liftedList (inputs e F) (g M) := by
  rw [inputs_cons,liftedList]
  congr 1
  ext z
  simp [inputs,Function.comp_def,hc]

end Q473Plus.Lie.Greenberg.RawOps

