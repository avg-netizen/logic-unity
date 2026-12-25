cd /home/other/storage/projects/palace2/projects/logic-unity
A=lanes/main/agents-2026-12-23; W=$A/patterns-lean
bash $A/tools/build.sh $W/$1.log "$2"
tail -4 $W/$1.log
