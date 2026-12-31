module
public import HeunSpectralTrees.Phase.Checked
public import HeunSpectralTrees.Phase.Forms

/-! The phase table in thousandths and the finite tests in millionths. -/

@[expose] public noncomputable section
namespace HeunSpectralTrees.Phase.Grid

def tab (half : Bool) (t : ℕ) : ℕ :=
  if t < 8 then if half then 1004 else 1050
  else if t < 9 then if half then 952 else 970
  else if t < 10 then if half then 938 else 958
  else if t < 11 then if half then 923 else 945
  else if t < 12 then if half then 905 else 932
  else if t < 13 then if half then 886 else 919
  else if t < 14 then if half then 866 else 905
  else if t < 15 then if half then 844 else 890
  else if t < 16 then if half then 821 else 876
  else if t < 17 then if half then 818 else 861
  else if t < 18 then if half then 818 else 846
  else if t < 19 then if half then 818 else 830
  else 818

inductive Panel where
  | half | low | high | top
  deriving DecidableEq

def Panel.upper : Panel → Bool
  | .half | .low => false
  | .high | .top => true

def Panel.short : Panel → Bool
  | .half => true
  | _ => false

def Panel.left (p : Panel) (j : ℕ) :=
  match p with
  | .high => 600-2*j
  | _ => j

def Panel.right (p : Panel) (j : ℕ) :=
  match p with
  | .half => 300-j
  | .low => 600-2*j
  | _ => 600-j

def Panel.first : Panel → ℕ
  | .top => 200
  | _ => 0

def Panel.last : Panel → ℕ
  | .half => 150
  | .low | .high => 200
  | .top => 300

def step (j : ℕ) : ℕ := if j < 3 then 3 else 6

def reserve (j : ℕ) : ℕ := if j < 3 then 140 else 1226

def debit (j : ℕ) : ℕ := if j < 3 then 346 else 2047

def target (p : Panel) (j : ℕ) := tab p.short (j/6)*1000 - debit j

def knots (l u s : ℕ) := u :: (List.range ((u-l)/s+1)).map fun n => l+n*s

def columns (p : Panel) (j : ℕ) := knots (p.left j) (p.right j) (step j)

def rows : Panel → List ℕ
  | .top => knots 200 300 3
  | p => knots 0 3 1 ++ knots 3 p.last 3

def realNum (i j : ℕ) (x y z : ℤ) :=
  ((rx i).1-(rx j).1)*x + (ry i).1*y - (ry j).1*z

def imagNum (i j : ℕ) (x y z : ℤ) :=
  ((rx i).2+(rx j).2)*x + (ry i).2*y + (ry j).2*z

def fits (i j w : ℕ) (e : Entry) : Bool :=
  let x := e.x.num i j
  let y := e.y.num i j
  let z := e.z.num i j
  let r := realNum i j x y z
  let s := imagNum i j x y z
  decide ((r^2+s^2)*10^12 ≤ (600*w*scale:ℕ)^2)

def row (p : Panel) (j : ℕ) :=
  (columns p j).all fun i => (tests p.upper).all (fits i j (target p j))

def panel (p : Panel) := (rows p).all (row p)

end HeunSpectralTrees.Phase.Grid
