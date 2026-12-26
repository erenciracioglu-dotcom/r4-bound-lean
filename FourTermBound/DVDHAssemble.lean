module

public import FourTermBound.DVDHOuterPair
public import FourTermBound.DVDHLocal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Smoothing
variable {W : Signal.Coordinates F H₀ J.sites b B r t}
  {g : Orbit n d k} {P : DI.Sample.Path n J.n} {K₀ : Vec t →ₗ[ℝ] Signal.Pair d k}
  {a : Fin t → Pt J.n → ℝ} (T : ∀ j, Phase.Parts J L (a j)) (S : DK.Frame t)
  {c : Vec t}

variable {S} {Y : Pt n → Vec t}

def adjusted (F : Test d k) (g : Orbit n d k) (K₀ : Vec t →ₗ[ℝ] Signal.Pair d k)
    (S : DK.Frame t) (Y : Pt n → Vec t) (hY : Phase.Coordinates Y) :=
  product F.G g (embed K₀ (Phase.middle_affine S hY))

lemma adjusted_at (hY : Phase.Coordinates Y) (x : Pt n) :
    pointAt (adjusted F g K₀ S Y hY) x = F.G.prod (pointAt g x) (K₀ (Phase.middle S Y x)) :=
  rfl

lemma make_left (S : DK.Frame t) (h : Shape W g P K₀) (c : Vec t) :
    ∃ E : DS.Factor J.n d k, ∀ y, E.eval (asReal y) =
      F.G.prod (W.e y) ((W.direction y).J (Phase.slowLift T S y+c)) := by
  obtain ⟨g',hg'⟩ := h.poly
  obtain ⟨E,he⟩ := to_factor (product F.G g'
    (embed K₀ ((Phase.slow_affine T S).add (Phase.Coordinates.const c))))
  refine ⟨E,fun y => ?_⟩
  rw [he,hg',h.fixed]
  rfl

theorem make_outer (h : Shape W g P K₀) (hm : Margin W S L H)
    (hc : Bounded c 1) :
    ∃ Q : Exterior (whole J) H d k, ∀ y m, Q.evaluate F y m =
      F.G.prod (F.G.prod (W.e y) ((W.direction y).J (Phase.slowLift T S y+c)))
        (F.G.prod m (F.G.prod ((W.direction y).J (Phase.fastLift T S y)) (W.right y))) := by
  obtain ⟨E,he⟩ := make_left T S h c
  let R := W.direction 0
  obtain ⟨C⟩ := Phase.action R (W.periods 0 J.origin)
  let Q : Exterior (whole J) H d k := {
    left := E
    q := Phase.denom T S * W.q
    u := Phase.rightX R T S C W.U W.q
    t := Phase.rightZ R T S C W.U W.V W.q
    pos := Nat.mul_pos (Phase.positive T S) W.positive
    bound := right_size T h hm
    values := by
      intro y hy
      rw [whole_support] at hy
      rw [he]
      exact left_values T h hm hc hy
    respect := fun y y' ht => Phase.right_mod R T S C W.U W.V W.q ht (h.residue _ y y') }
  refine ⟨Q,fun y m => ?_⟩
  have hd : (W.direction y).J = R.J := (h.fixed y).trans (h.fixed 0).symm
  rw [Exterior.evaluate,Law.assoc]
  change F.G.prod (E.eval (asReal y)) (F.G.prod m (DQ.pair (Phase.denom T S * W.q)
    (Phase.rightX R T S C W.U W.q y) (Phase.rightZ R T S C W.U W.V W.q y))) = _
  rw [← Phase.right_eval R T S C W.U W.V W.positive,he,hd]
  rfl

theorem reassembled {A : DI.Item} {H₀ : AddSubgroup (Vec A.k)}
    {W : Signal.Coordinates A.F H₀ J.sites b B r t}
    {g : Orbit n A.d A.k} {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
    (h : Shape W g P K₀) (hm : Margin W S L H)
    (hY : Phase.Coordinates Y) (hc : Bounded c 1) :
    realizable A (whole J) H (adjusted A.F g K₀ S Y hY) P
      (W.reassemble (Phase.slowLift T S) (Phase.middle S (Y ∘ site P))
        (Phase.fastLift T S) c) := by
  obtain ⟨Q,hQ⟩ := make_outer T h hm hc
  refine ⟨Q,fun y _ => ?_⟩
  rw [raw,hQ,adjusted_at,Signal.Coordinates.reassemble,h.value,h.fixed]
  rfl

end DH
end FourTerm
