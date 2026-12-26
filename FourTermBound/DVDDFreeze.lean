module

public import FourTermBound.DVDDWeight
public import FourTermBound.DVDDShift
public import FourTermBound.DVDDTube

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin J.n d)} {U : Submodule ℝ (Twin J.n d)} {C : ℝ}

variable {V : Submodule ℝ (Twin J.n d)} {P : Bi (Twin J.n d)} {s t : ℝ}
  {z w : Twin J.n d}

variable {c : Vec d} {a : Pt J.n} {p : Pt d}

def raw (G : Law d 1) (X : Line m d) (c : Vec d) (Z : Pt m → ℝ)
    (x : Pt m) (p : Pt d) := Z x - G.cross (X x+c) (asReal p) 0

def frozen (φ : Vec d → ℂ) (G : Law d 1) (X : Line m d) (c : Vec d)
    (Z : Pt m → ℝ) (a : Pt m) (p : Pt d) (x : Pt m) :=
  weigh φ (X x+c) fun q => wave (raw G X c Z (x+a) (q+p))

def cost (m d : ℕ) (L r : ℝ) :=
  m*(2*r)*(2:ℝ)^d + ((2:ℝ)^d+2^d)*(exp L*r)

lemma freeze_point (h : Amplitude φ L) (G : Law d 1) (Z : Pt J.n → ℝ) (c : Vec d)
    (hr : 0 ≤ r) (ht : Tube J X (lattice a p) r) (x : Pt J.n) :
    ‖reading φ G (X (x+a)+c) (Z (x+a))-frozen φ G X c Z a p x‖ ≤
      ((2:ℝ)^d+2^d)*(exp L*r) := by
  rw [read_change _ _ _ p,frozen]
  refine h.distance (fun _ => (wave.norm _).le) hr ?_
  rw [map_add,show X x+X a+c-asReal p-(X x+c) = X a-asReal p by abel]
  exact (Tube.lattice.mp ht).2

theorem freeze (h : Amplitude φ L) (G : Law d 1) (Z : Pt J.n → ℝ) (c : Vec d)
    (hr : 0 ≤ r) (ht : Tube J X (lattice a p) r) :
    ‖cavg J.sites (fun x => reading φ G (X x+c) (Z x)) -
      cavg J.sites (frozen φ G X c Z a p)‖ ≤ cost J.n d L r := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (cavg J.sites fun x => reading φ G (X (x+a)+c) (Z (x+a))) _).trans
  unfold cost
  apply add_le_add
  · rw [norm_sub_rev]
    exact translate (J:=J) (f:=fun x => reading φ G (X x+c) (Z x)) (z:=a) (by positivity) (fun _ => h.cap_reading _ _ _) ht.horiz
  exact cavg.dist ⟨_,J.origin⟩ (fun _ _ => freeze_point h G Z c hr ht _)

end DD
end FourTerm
