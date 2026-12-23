python3 mk.py $1.lean BasesUnstCone,OpsCountForm "${@:2}"
sed -i '0,/^variable {P Q R U V X Y H A B/s//variable {A B C D T X₁ X₂ Y₁ Y₂ : Pat} {ws : List ℕ}\n-- &/' $1.lean
./checklib.sh $1
