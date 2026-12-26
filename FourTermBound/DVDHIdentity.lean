module

public import FourTermBound.DVDHLocal
public import FourTermBound.DVTheSameOrbit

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


open Stretch CX
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

variable {P : DI.Sample.Path n J.n} {g : Orbit n A.d A.k} {Q : Exterior V H A.d A.k}
  {v : Vec A.k}

def flat (m : ℕ) : Form m := ⟨0,0,0,fun _ _ => rfl⟩

def neutral (V : Progressions m) (d k : ℕ) (hp : 0 ≤ H) : Exterior V H d k where
  left := ⟨fun _ => flat m,fun _ => flat m,fun _ => rfl⟩
  q := 1
  u := 0
  t := 0
  pos := Nat.zero_lt_one
  bound := by rw [Nat.cast_one]; exact one_le_exp hp
  values := by
    intro y _
    simp [DS.Factor.eval,Bounded,values,flat,Form.eval]
    constructor <;> intro _ <;> positivity
  respect := by simp [Smoothing.Matches]

lemma neutral_val (hp : 0 ≤ H) (y : Pt J.n) (a : Signal.Pair d k) :
    (neutral V d k hp).evaluate F y a = a := by
  ext j <;> simp [Exterior.evaluate,neutral,DS.Factor.eval,values,flat,Form.eval,Law.prod,
    Law.cross,DQ.pair,DQ.frac]

lemma affine_site (P : DI.Sample.Path n m) (i : Fin n) : Affine fun y => (site P y i:ℝ) := by
  simp only [site,Pi.add_apply,Int.cast_add]
  exact (Affine.const _).add (Affine.intCoord (motion P.1) i)

def pull (g : Orbit n d k) (P : DI.Sample.Path n m) : Orbit m d k where
  X := g.X ∘ site P
  Z := g.Z ∘ site P
  aff j := (g.aff j).substitute (affine_site P)
  quad i := (g.quad i).substitute (affine_site P)

/-- Check the match on every sample already carrying an ambient orbit. -/
lemma already (hb : 100 ≤ b) (hf : Data A.F b) (hp : 0 ≤ H)
    (hs : exp (-b) ≤ carried A g V w P) : related A V b H w g P := by
  refine ⟨pull g P,hs,Signal.direct hf (reduced hb) hb ⟨neutral V _ _ hp,?_⟩⟩
  intro i _
  rw [raw,neutral_val]
  rfl

end DH
end FourTerm
